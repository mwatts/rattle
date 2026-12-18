# Engineering Blueprint: Freestanding (`no_std`) Target, `volatile` MMIO, and Kernel Assembly (#15)

This blueprint defines an end-to-end architecture for bare-metal (`no_std`) targets, `volatile` MMIO/compiler fences, privileged kernel assembly, and formal verification against `x86-model/x86` in Rattle. Every path and symbol below references the current codebase directly.

---

## Section 1: Freestanding (`no_std`) Target & Linker Architecture

### 1.1 Target Selection, Attributes & Stdlib Aliasing
Today the compiler hardcodes a single hosted Linux target end-to-end:

- **`rattle/compiler/resolve/src/collect/options.rt`**
  - `BuildTarget` (lines 167–184) has only one variant: `BuildTarget::X64Linux` (`"x86_64-linux"`). `Encode for BuildTarget` serializes `0u8`.
  - `Edition::default_targets` returns `vec![BuildTarget::X64Linux]`.
  - `Definitions::targets` validates every dependency supports all targets declared in `#![targets(...)]` (`Error::DependencyLacksTarget(*target)`).
  - **`Definitions::read_libraries` (lines 209–217):** For `.rs` crate roots, if `"std"` is a dependency, it automatically registers `"core"` and `"alloc"` as aliases pointing to `std`. **`#![no_std]` is already syntactically accepted** by `rattle/compiler/resolve/src/attributes.rt:105` (`"no_std" if is_rs && is_bare(attribute) => Ok(())`), but crate resolution still expects `std` unless `core` (and optionally `alloc`) are passed explicitly.
- **`rattle/compiler/driver/src/outputs.rt`**
  - Hardcodes `const TARGET: BuildTarget = BuildTarget::X64Linux;` (line 44) and rejects crates missing it with `Error::UnsupportedTarget(TARGET)` (line 412).
- **`rattle/compiler/cli/src/arguments.rt`**
  - Has no `--target` or linker-base (`-Ttext` / `--image-base` / `--kernel`) CLI flag; `--stack-size` is capped by `runtime::MAX_STACK_BYTES`.

#### Required Changes
1. **Expand `BuildTarget` (`rattle/compiler/resolve/src/collect/options.rt`):** Add `BuildTarget::X64None` (`"x86_64-none"`) and `BuildTarget::Aarch64None` (`"aarch64-none"`), threading `target: BuildTarget` dynamically into `rattle/compiler/driver/src/outputs.rt` and CLI `--target`.
2. **True `no_std` Crate Wiring:** When the crate root carries `#![no_std]`, do not require `std` or alias `core`/`alloc` to `std` in `read_libraries`. Allow standalone `core` (+ optional `alloc`) graphs under `BuildTarget::X64None` / `Aarch64None`.
3. **Custom Entry & Panic Hook:** Relax `rattle/compiler/backend/codegen/src/program.rt::declare_main` for freestanding targets to support `#[no_mangle] pub extern "C" fn _start() -> !` (or `#[start]`) and user-supplied `#[panic_handler]`.

---

### 1.2 Decoupling `rattle/compiler/backend/runtime/src/` from Linux
`rattle/compiler/backend/runtime/src/` currently embeds `#![targets("x86_64-linux")]` (`lib.rt`) and assumes a Linux user-space process with 15 syscalls (`linux.rt`, `calls.rt`), stack probing, auxv/vDSO parsing, and `r14`/`r15` invariants.

| File | Current Linux / Hosted Coupling | Bare-Metal (`x86_64-none`) Adaptation |
|---|---|---|
| `lib.rt` | `Starter::{Linux, Libc}`; `with_start()` always emits `Runtime::{Start, Overflow, MapPages, UnmapPages, Spawn, Wait, Wake, IgnoreAction, Panic, RemapPages, Settings}`, `inputs::bounds()`, `report_if_wanted()`, `system_calls()`. | Add `Starter::BareMetal` (or `Starter::Kernel`). Omit `system_calls()`, `inputs::bounds()`, thread/futex hooks, and dynamic mmap hooks unless backed by a kernel allocator hook. |
| `thread.rt` | `run_program()` queries `SYS_SYSINFO` & `SYS_GETRLIMIT`; `run_main()` runs `fill_in_pointers()`, sets `r15 = rbx + reserve`, `rbp = 0`, `r14 = 0`, calls `fills.make_tables(asm)`, `ignore_broken_pipes()`, `main`, then `SYS_EXIT_GROUP`. | Boot stub sets `rsp`, zeros `.bss`, sets `r14 = 0` (or per-CPU TLS delta) and `r15` (stack lower limit), initializes `fills.make_tables(asm)`, and jumps to kernel entry. `Panic` invokes kernel panic handler or `cli; hlt`. |
| `launch.rt` | `ask_for_memory()` (`SYS_SYSINFO`), `ask_for_limit()` (`SYS_GETRLIMIT`), `probe()` (`SYS_RT_SIGPROCMASK`). | Remove completely on `Starter::BareMetal`. |
| `linux.rt` & `calls.rt` | 15 x86-64 `syscall` numbers + 300+ syscall `CALLS` whitelist. | Gate behind `BuildTarget::X64Linux`. |
| `report.rt` | Emits `SYS_PWRITEV2` to `STANDARD_ERROR = 2`. | Redirect `report()` to `#[panic_handler]` / UART writer or halt/trap. |
| `pages.rt`, `slots.rt`, `futex.rt` | `SYS_MMAP`/`MUNMAP`/`MREMAP`/`MADVISE`/`FUTEX`. | Omit for bare-metal `core` builds; pluggable page/heap hooks for `alloc`. |
| `vdso.rt` | Walks auxv `AT_SYSINFO_EHDR = 33` for `__vdso_clock_gettime`. | Omit completely on bare metal (use RDTSC/HPET/APIC timer). |

#### Critical Register & Stack-Check Invariants
1. **`r15` (stack overflow limit):** `rattle/compiler/backend/codegen/baseline/src/prologue.rt` and `codegen.rt` compare `rsp` against `r15` and branch to `Runtime::Overflow`. Either initialize `r15` on boot and every stack/IST switch, or add a `--no-stack-probe` flag / kernel-function attribute (mandatory in early boot and double-fault/NMI IST handlers).
2. **`r14` (TLS offset register):** `rattle/compiler/backend/codegen/optimizing/emit/src/rewrite.rt:379` lowers `Target::ThreadOffset => copy(RAX, R14)`. Boot and trap stubs must initialize/preserve `r14`.
3. **Keep pure runtime helpers:** `tables::object(limits)` and `byte_routines()` (`Copy`, `Fill`, `Compare`, `Remainder`) have zero OS assumptions and can be reused unchanged.

---

### 1.3 ELF Linker (`rattle/compiler/backend/link/src/`) for Bare Metal
Currently `link/src/` emits only a static-PIE user-space Linux ELF starting at address `0`:
- `elf.rt` writes `ET_DYN` (`3`), `SEGMENT_COUNT = 7` (`PT_PHDR`, `PT_LOAD`×3, `PT_DYNAMIC`, `PT_GNU_STACK`, `PT_NOTE`), and `R_X86_64_RELATIVE` relocations.
- `elf/format.rt:169-171` hardcodes `p_offset = p_vaddr = p_paddr = self.address`.
- `layout.rt:156` resolves `Marker::LoadAddress` to `0`.

**Minimal Bare-Metal Linker Extensions (`LinkMode::BareMetalElf`):**
1. Emit `ET_EXEC` (`2`) with configurable `--load-paddr` / `-Ttext` separating `file_offset`, `p_paddr`, and `p_vaddr` on `Segment`.
2. Resolve `Marker::LoadAddress` to `config.vaddr_base` (e.g., `0x10_0000` for identity-mapped QEMU `-kernel` or `0xFFFF_FFFF_8000_0000` for higher-half with `p_paddr = 0x10_0000`).
3. Place `Section::BootHeader` within the first 8 KiB / 32 KiB for Multiboot2 / Xen PVH `PT_NOTE`.
4. Support `#[link_section = "..."]` for a low-half 32-bit → 64-bit long-mode trampoline.

---

## Section 2: `volatile` MMIO & Hardware Fences (Core + MIR + Passes + Codegen)

### 2.1 Confirmed Gaps Today
Zero `volatile` or true `compiler_fence` semantics exist anywhere in Rattle today:
1. **`rattle/library/core/src/ptr/accesses.rt` & `intrinsics.rt`:** No `read_volatile`, `write_volatile`, `volatile_load`, `volatile_store`, or `compiler_fence`.
2. **`rattle/library/core/src/sync/atomic.rt:26-36`:** `compiler_fence(order)` delegates directly to `fence(order)` (which only acts on `Ordering::SeqCst` via `lock xchg`) — so `Acquire`/`Release`/`AcqRel`/`Relaxed` are total no-ops while `SeqCst` emits an unintended hardware fence.
3. **`rattle/compiler/backend/passes/optimize/src/uses.rt:43-68`:** `is_removable(rvalue)` defaults `_ => true` — **which includes `Rvalue::Load`**, so unused MMIO reads are deleted by `sweep.rt`.
4. **`rattle/compiler/backend/codegen/quick/`:** Performs redundant load elimination & store-to-load forwarding (`improve/recall.rt:211-309`), and `black_box` is a no-op (`from_mir/rvalues.rt:328-351`).
5. **`rattle/compiler/backend/codegen/optimizing/`:** `simplify` performs load CSE (`walk/memory.rt:131-142`), DSE of duplicate stores (`walk/memory/stores.rt:217-240`), loop hoisting (`motion/`), and RMW instruction fusion (`x86/select/src/memory.rt:228-257`).

### 2.2 Minimal End-to-End Design
Model volatile operations and compiler fences as **dedicated `Intrinsic`s** (following `Target::Opaque` / `Target::ReleaseStore`):
- **`core`:** Add `core::intrinsics::{volatile_load, volatile_store, compiler_fence}`, `core::ptr::{read_volatile, write_volatile}`, and fix `core::sync::atomic::compiler_fence`.
- **Resolve / MIR / Lower:** Register the 3 intrinsics in `resolve/src/headers/intrinsic.rt`, add `Intrinsic::{VolatileLoad(Ty), VolatileStore(Ty), CompilerFence}` in `mir/src/operator.rt`, and lower in `lower/src/emitter/calls.rt`.
- **MIR Optimizer:** Mark all 3 non-removable in `passes/optimize/src/uses.rt`.
- **Codegen:**
  - `baseline`: emit uncached single-width load/store (`CompilerFence` is a no-op).
  - `quick`: mark `spares_memory(kind) = false` and skip `twin_of`/`look_for_load`.
  - `optimizing` (`-O3`): lower to `Inst::Call(Target::{VolatileLoad(Width), VolatileStore(Width), CompilerFence})` — `walk.rt:605` calls `memory::forget(w)` on every `Inst::Call`, preventing CSE, DSE, hoisting, forwarding, and RMW fusion (`CompilerFence` emits 0 bytes).
  - AArch64 (`#3`): emit exact-width `ldr[b|h]/str[b|h]` with no `ldp`/`stp` pair coalescing so KVM/QEMU MMIO syndrome decoding stays valid.

---

## Section 3: Kernel Boot, Trap/Interrupt Stubs & Privileged Assembly

### 3.1 Why `asm fn` Cannot Be Used for Kernel Stubs
Per `rattle/logic/assembly/README.md`, `asm fn` models only pure-compute leaf routines over scalar/borrowed arguments (`general`, `vector`, `mask`, `flags`). It forbids statics, arbitrary pointers, `push`/`pop`, calls, atomics, and has no model of `CR0/CR2/CR3/CR4`, `EFER`, MSRs, `GDTR`/`IDTR`/`TSS`, `swapgs`, `in`/`out`, `cli`/`sti`/`hlt`, `invlpg`, or `iretq`/`eret`.

### 3.2 Recommended Mechanism: `Program.assembly` (`beside`)
Rattle already provides a clean link-time assembly hook in `rattle/compiler/backend/build/beside/src/lib.rt` and `codegen/src/linked.rt::executable_beside` that links `Definition`s (`Contents::Code` + relocations, no MIR) into `Program.assembly`. Use it for:
1. **Boot stub (`_start`):** GDT/TSS, initial PML4/PDPT/PD (`mov cr3`), PAE/NXE/LME, zero `.bss`, initial `rsp`, `r14 = 0`, `r15 = stack_limit`, `fills.make_tables()`, call `kernel_main`.
2. **Trap/Interrupt trampolines:** Save GPRs, build `&mut TrapFrame`, `swapgs` if CPL=3, set `r14`/`r15`, call `extern "C" fn trap_dispatch`, restore, and `iretq`.
3. **Privileged `extern "C"` primitives:** `lgdt`, `lidt`, `ltr`, `read_cr2/3`, `write_cr3`, `invlpg`, `cli`, `sti`, `sti; hlt`, `rdmsr`/`wrmsr`, `rdtsc`, `inb/w/l`, `outb/w/l`, and `switch_context`.

---

## Section 4: Formal Verification Bridge via `x86-model/x86`

- **Huge existing asset:** `x86-model/x86` (dual Lean + AnTT semantics) already models real/protected/compat/64-bit modes, paging/TLBs/shootdowns, GDT/IDT/TSS interrupts, MSRs, **x2APIC**, VMX/SVM, and x86-TSO (`Ex86IsTso`), and `x86-run --boot` boots 64-bit Linux across **4 CPUs**.
- **Key constraint (`x86-model/x86/docs/COVERAGE.md`):** Device MMIO (`xAPIC`, I/O APIC, PCI BARs) is **not** modeled and gets `stuck`, **but 16550 Port-I/O UART (`0x3f8`), PIC, PIT, and MSR-based `x2APIC` (including SMP `SIPI` startup and IPIs) ARE modeled.**
- **Pragmatic kernel HAL strategy:** Build the x86-64 microkernel HAL on **Port-I/O UART (`0x3f8`) + `x2APIC` MSRs** so the exact same kernel image boots on **both QEMU and `x86-run --boot`**.
- **Proof split:** Prove pure kernel data structures (frame allocator, page-table logic, capability tables, scheduler) with `rattle verdict` (`IsBuiltFrom`), and introduce a `PrivilegedContract` layer over `x86-model/x86/antt/X86` state predicates for the `beside` boot/trap/context-switch stubs. Add a future `MemRegion::Mmio` event type to `x86-model/x86` when MMIO device verification is needed.

---

## Section 5: Pragmatic Staged Roadmap

| Stage | Deliverable | Exit Criteria |
|---|---|---|
| **0: "Hello UART"** | `BuildTarget::X64None`, `Starter::BareMetal`, `ET_EXEC` fixed load addr, boot stub + `outb` COM1 (`0x3f8`). | Boots in **both** `qemu-system-x86_64 -kernel` and `x86-run` printing `"Hello UART\n"`. |
| **1: `volatile` & `compiler_fence`** | Core/MIR/optimizer/codegen (`baseline`, `quick`, `-O3`) support for `read_volatile`/`write_volatile`/`compiler_fence`. | Disassembly tests verify zero sweeping, hoisting, CSE, DSE, or RMW fusion on volatile accesses. |
| **2: Traps, Panic & Paging** | GDT/TSS/IST, 256-vector IDT trampolines, COM1 panic handler, 4 KiB/2 MiB paging, `#![no_std]` frame allocator. | `#PF`/`#DE` print diagnostics in Rattle handler and recover/halt cleanly in QEMU. |
| **3: SMP & Preemption (`x2APIC`)** | `x2APIC` MSRs, AP `SIPI` startup, IPI TLB shootdowns, timer preemption + `switch_context`. | 4-CPU SMP kernel passes work-queue & preemption tests on QEMU (`-smp 4`) and `x86-run` (`-c 4`). |
| **4: AArch64 Freestanding** | `BuildTarget::Aarch64None`, `EM_AARCH64 = 183` `ET_EXEC`, EL2→EL1 boot, `VBAR_EL1`, PL011 UART (`0x0900_0000`). | Boots in `qemu-system-aarch64 -M virt` printing PL011 output + handling timer IRQs. |
| **5: Verified Microkernel** | `rattle verdict` proofs for pure kernel subsystems + `PrivilegedContract` against `x86-model/x86/antt/X86`. | End-to-end machine-checked kernel invariants with explicit `beside` stub contracts. |
