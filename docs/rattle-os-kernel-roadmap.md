# Verified Microkernel Roadmap (x86-64 & AArch64 QEMU)

Concrete milestone plan connecting Rattle's freestanding compiler blueprint ([`freestanding-os-blueprint.md`](freestanding-os-blueprint.md)), the `x86-model/x86` formal model, the `arm64-model/` Lean 4 bare-metal kernels, and the verified `rattle-sys/` primitives (`codec`, `crc32c`, `PagePool`, `raft`, and in-progress `os_alloc`) into a dual-architecture verified microkernel roadmap.

> **Scope & Status:** Read-only architecture and milestone plan. Every cited path and line number was verified against this repository tree. Items marked *Wave 14 in progress* (`rattle-sys/os_alloc/` and `arm64-model/Arm64/BareKernel.lean`) are planned/underway and not yet counted as verified.

---

## 1. Architecture Convergence Diagram

```mermaid
flowchart TB
    subgraph Compiler["Rattle Compiler Extensions (freestanding-os-blueprint.md)"]
        TGT["BuildTarget::{X64None, Aarch64None}<br/>#![no_std] · Starter::BareMetal · ET_EXEC"]
        VOL["volatile_load / volatile_store / compiler_fence<br/>Fix is_removable(Rvalue::Load)"]
        ASM["Program.assembly (beside) stubs<br/>boot · trap/IRQ · context switch"]
    end

    subgraph Verified["Verified Kernel Subsystems (rattle-sys/)"]
        ALLOC["os_alloc (Wave 14 in progress)<br/>Physical page-frame bitmap<br/>no_double_alloc · frame_conservation"]
        POOL["PagePool + codec + crc32c<br/>rattle-sys/src/ · proofs/"]
        RAFT["raft (rattle-sys/raft/)<br/>election_safety_single_vote · commit_monotone"]
    end

    subgraph X64["x86-64 Microkernel Target"]
        X86M["x86-model/x86 (dual Lean + AnTT)<br/>Port-I/O UART (0x3f8) + x2APIC MSRs"]
        QEMU64["qemu-system-x86_64 -kernel<br/>& x86-run --boot (4 CPUs)"]
    end

    subgraph A64["AArch64 Microkernel Target"]
        BM["arm64-model/Arm64/BareMetal.lean<br/>hello + fib(10)=55 on PL011 UART0 (0x09000000)"]
        BK["arm64-model/Arm64/BareKernel.lean (Wave 14 in progress)<br/>bsearch + CRC-32C self-test + PSCI SYSTEM_OFF"]
        QEMUA64["qemu-system-aarch64 -M virt -bios none"]
    end

    TGT --> X64
    TGT --> A64
    VOL --> X64
    VOL --> A64
    ASM --> X64
    ASM --> A64
    ALLOC --> X64
    ALLOC --> A64
    POOL --> X64
    POOL --> A64
    RAFT --> X64
    X86M --> QEMU64
    BM --> QEMUA64
    BK --> QEMUA64
```

---

## 2. Verified Compiler & Model Foundations

### 2.1 Freestanding Compiler Gaps (`docs/freestanding-os-blueprint.md`)

| Area | Repository Location | Verified Gap Today | Required Change |
|---|---|---|---|
| **Target enum & `#![no_std]`** | `rattle/compiler/resolve/src/collect/options.rt:167-184,209-217`, `rattle/compiler/resolve/src/attributes.rt:105` | Only `BuildTarget::X64Linux` exists; `#![no_std]` is syntactically accepted at line 105, but `read_libraries` still aliases `core`/`alloc` to `std`. | Add `BuildTarget::X64None` (`"x86_64-none"`) and `BuildTarget::Aarch64None` (`"aarch64-none"`); support standalone `core` (+ optional `alloc`) graphs. |
| **Driver & CLI** | `rattle/compiler/driver/src/outputs.rt:44,412`, `rattle/compiler/cli/src/arguments.rt` | Hardcodes `const TARGET = BuildTarget::X64Linux`; no `--target` or `-Ttext` / `--load-paddr` flag. | Thread active `BuildTarget` through `Session` and expose `--target` / `--load-paddr`. |
| **Runtime decoupling** | `rattle/compiler/backend/runtime/src/{lib,thread,launch,linux,calls,report,pages,slots,futex,vdso}.rt` | Assumes Linux process with 15 syscalls, auxv/vDSO, and `SYS_EXIT_GROUP`. | Add `Starter::BareMetal`; omit Linux syscall/auxv/futex routines while preserving pure `tables::object()` and `byte_routines()`. |
| **ELF linker** | `rattle/compiler/backend/link/src/elf.rt`, `elf/format.rt:169-171`, `layout.rt:156` | Emits `ET_DYN` (`3`) static PIE with `p_offset = p_vaddr = p_paddr` and `LoadAddress = 0`. | Add `LinkMode::BareMetalElf` emitting `ET_EXEC` (`2`) with separate `p_paddr`/`p_vaddr` and configurable `Marker::LoadAddress` (e.g., `0x10_0000` or higher-half). |
| **`volatile` & `compiler_fence`** | `rattle/library/core/src/sync/atomic.rt:26-36`, `rattle/compiler/backend/passes/optimize/src/uses.rt:43-68` | `compiler_fence` delegates to `fence(order)` (no-op except `SeqCst` `lock xchg`). `is_removable(rvalue)` defaults `_ => true`, **which includes `Rvalue::Load`** (unused MMIO reads are deleted). | Add `core::intrinsics::{volatile_load, volatile_store, compiler_fence}`; mark non-removable in `uses.rt` and inhibit CSE/DSE/hoisting/RMW fusion in `quick` and `optimizing` (`freestanding-os-blueprint.md:65-82`). |
| **Privileged assembly** | `rattle/compiler/backend/build/beside/src/lib.rt`, `rattle/compiler/backend/codegen/src/linked.rt` | `asm fn` forbids statics, pointers, calls, and privileged ops (`CR*`, MSRs, `GDTR`/`IDTR`, `iretq`/`eret`). | Emit boot, trap/IRQ, and `switch_context` trampolines via `Program.assembly` (`beside`). |

### 2.2 Formal Machine Models

- **x86-64 (`x86-model/x86`):** Per `freestanding-os-blueprint.md:99-104`, `x86-model/x86` (dual Lean + AnTT semantics) models 64-bit mode, paging/TLB shootdowns, GDT/IDT/TSS interrupts, MSRs, **x2APIC** (including SMP `SIPI` and IPIs), and **16550 Port-I/O UART (`0x3f8`)**, while device MMIO (`xAPIC`, I/O APIC, PCI BARs) is unmodeled and gets `stuck`.
  - **Design rule:** Target **Port-I/O UART (`0x3f8`) + `x2APIC` MSRs** on x86-64 so the exact same kernel binary boots under both `qemu-system-x86_64 -kernel` and `x86-run --boot`.
- **AArch64 (`arm64-model/Arm64/BareMetal.lean`):**
  - PL011 UART0 MMIO at `0x09000000` (`BareMetal.lean:9`), flat binary emission via `Arm64.encode` (`BareMetal.lean:35-36,83-84`), and PSCI `SYSTEM_OFF` (`0x84000008`, `hvc #0` at `BareMetal.lean:26-28,78-80`).
  - Proven round-trip theorems `helloUartInstrs_decode_encode` (`BareMetal.lean:39-41`) and `fibUartInstrs_decode_encode` (`BareMetal.lean:87-89`) — both verified to boot on `qemu-system-aarch64 -M virt -bios none -kernel` (`arm64-model/scripts/boot_qemu.sh`, `arm64-model/scripts/boot_qemu_fib.sh` printing `fib(10)=55`).
  - *Wave 14 in progress:* `arm64-model/Arm64/BareKernel.lean` extends this with `sp` initialization, in-kernel binary search + CRC-32C self-test, multi-line PL011 UART boot report, and PSCI shutdown (`boot_qemu_kernel.sh`).

### 2.3 Verified Kernel Subsystems (`rattle-sys/`)

| Subsystem | Location | Key Verified Theorems | Role in Microkernel |
|---|---|---|---|
| `codec` & `crc32c` | `rattle-sys/src/{codec,crc32c}.rt`, `proofs/CrashDisk.antt` | `decode_encode_record`, `crc32c_bytes-lt` | Frame/boot-info serialization & self-test integrity checks |
| `PagePool` | `rattle-sys/src/pool.rt`, `proofs/Lib.antt` | `pool-impl-PagePool-{alloc,free_page}-invariant_of-self` | Fixed-capacity 4 KiB kernel object/buffer pool |
| `raft` | `rattle-sys/raft/proofs/Lib.antt` | `term_monotone`, `election_safety_single_vote`, `commit_monotone`, `log_prefix_preserved` | Replicated control-plane / cluster metadata consensus |
| `os_alloc` *(Wave 14 in progress)* | `rattle-sys/os_alloc/` | Planned: `no_double_alloc`, `free_restores_frame`, `frame_conservation` | Bare-metal physical page-frame bitmap allocator |

---

## 3. Dual-Architecture Microkernel Milestone Plan

| Milestone | x86-64 QEMU + `x86-run` | AArch64 QEMU `virt` | Key Exit Criteria |
|---|---|---|---|
| **M0: Verified Bare-Metal Bring-Up** | Port-I/O COM1 (`0x3f8`) + `x2APIC` boot stub (`Starter::BareMetal`, `ET_EXEC`) | `BareMetal.lean` (`hello`, `fib(10)=55`) — **done**; `BareKernel.lean` (`bsearch` + `crc32c` self-test) — *Wave 14 in progress* | Clean serial output and deterministic halt/PSCI `SYSTEM_OFF` within 10s timeout. |
| **M1: `volatile` & `compiler_fence` Safe Codegen** | Implement `read_volatile`/`write_volatile`/`compiler_fence` across `core`/`mir`/`passes`/`x86` | Enforce exact-width `ldr[b|h]/str[b|h]` without `ldp`/`stp` coalescing (`freestanding-os-blueprint.md:82`) | Disassembly tests prove zero sweeping (`uses.rt`), hoisting, CSE, DSE, or RMW fusion on MMIO/volatile ops. |
| **M2: Physical Memory & Paging** | Integrate verified `os_alloc` + `PagePool` with 4 KiB/2 MiB PML4 paging and `#PF`/`#DE` IDT handlers | Integrate `os_alloc` + `PagePool` with `TTBR0_EL1`/`TTBR1_EL1` page tables and `VBAR_EL1` vector table | Boot-time frame conservation test passes; page-fault handlers emit structured diagnostics without panicking. |
| **M3: Timer, Preemption & SMP** | `x2APIC` timer MSR + AP `SIPI` startup + IPI TLB shootdowns (`-smp 4` QEMU and `x86-run -c 4`) | Generic timer (`CNTP_*`) IRQ + PSCI `CPU_ON` secondary cores + `dsb`/`tlbi` shootdowns | 4-CPU work-queue and preemptive context-switch stress tests pass without deadlock or corruption. |
| **M4: Verified Storage & Consensus Services** | Run verified `rattle-sys` (`wal`, `kv`, `tx`, `raft`) in isolated kernel/userspace tasks over virtio-blk | Run same verified `rattle-sys` services on AArch64 `BuildTarget::Aarch64None` / `Aarch64Darwin` | `tx_crash_atomicity` and `election_safety_single_vote` hold across simulated power-loss and partitions. |
| **M5: Formal `PrivilegedContract` Bridge** | Connect `beside` boot/trap/switch stubs to `x86-model/x86/antt/X86` state predicates | Connect `arm64-model/` ISA + `BareKernel` semantics to Rattle `refinement/` layer | Machine-checked kernel invariants with minimal, explicitly documented hardware assumptions. |

---

## 4. Open Engineering Decisions

1. **Stack-limit register (`r15` / `x28`) in early boot:** Decide between always initializing the stack-limit register on every boot/IST/exception stack vs adding a `#[no_stack_probe]` attribute for early trampolines (`freestanding-os-blueprint.md:43`).
2. **MMIO modeling in `x86-model/x86`:** Keep x86-64 HAL on Port-I/O UART + `x2APIC` MSRs for M0–M3; add `MemRegion::Mmio` only if PCI/NVMe MMIO device verification is prioritized after M4.
3. **Shared `os_alloc` ABI:** Keep `rattle-sys/os_alloc/` parameterized over `TOTAL_FRAMES` and 4 KiB (x86-64) vs 16 KiB (Apple Silicon Darwin) page granules so one verified bitmap implementation serves both bare-metal and hosted targets.
