# rattle_pagetable

Verified OS virtual-to-physical page table mapper enforcing **W^X** (Write XOR Execute) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `pagetable/src/lib.rt` are marked `#[total]`:

- `pt_init(pt)` — clears all page table entries.
- `is_wx_ok(perms)` — checks `(perms & PERM_WRITE) == 0 || (perms & PERM_EXEC) == 0`.
- `pt_map(pt, vpn, ppn, perms)` — maps `vpn -> (ppn, perms)` if W^X holds; rejects RWX without mutating `pt`.
- `pt_translate(pt, vpn)` — returns `Some(ppn)` if mapped, else `None`.
- `pt_unmap(pt, vpn)` — removes mapping for `vpn`.

## Verified Theorems (`pagetable/proofs/Lib.antt`)

- `translate_after_map` — W^X-valid `pt_map` makes `pt_translate` return `Some ppn`.
- `unmap_clears_translation` — `pt_unmap` clears `vpn` translation to `None` under `NoDupVpns`.
- `wx_xor_enforced_map`, `wx_xor_enforced_unmap` — preserve `AllWx` across every mapping transition.

## Build & Test

```bash
bazel build //pagetable:rattle_pagetable //pagetable/cli:pagetable_cli
python3 pagetable/tests/pagetable_dst.py ./bazel-bin/pagetable/cli/pagetable_cli
```
