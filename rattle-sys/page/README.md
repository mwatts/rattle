# `rattle_page` — Verified 4 KiB Slotted Page

A formally verified 4 KiB slotted page in Rattle with AnTT proofs, layered on `//:rattle_sys` (`codec::{encode_u32, decode_u32}` and `crc32c::crc32c`).

## Layout (4096 bytes)

| Byte Range | Field |
| --- | --- |
| `[0..4)` | `magic: u32 LE` (`0x52504147`) |
| `[4..8)` | `checksum: u32 LE` (CRC32C over bytes `[8..4096)`) |
| `[8..12)` | `slot_count: u32 LE` |
| `[12..16)` | `free_end: u32 LE` (starts at `4096`, grows downward) |
| `[16..16 + 8*slot_count)` | Slot directory growing forward: `(offset: u32 LE, len: u32 LE)` per slot; `(0, 0)` marks a deleted tombstone |
| `[16 + 8*slot_count..free_end)` | Free space gap |
| `[free_end..4096)` | Variable-length record payloads growing backward from byte `4096` |

## Verified `#[total]` Operations (`page/src/lib.rt`)

- `page_init` — initializes an empty valid 4 KiB page with `slot_count = 0`, `free_end = 4096`, and valid CRC32C checksum.
- `page_insert` — appends a variable-length payload if space permits (otherwise returns `None` leaving the page untouched), updates header + checksum, preserves `PageBoundsValid`, and guarantees `page_get_spec page.new slot ≡ Some payload`.
- `page_get` — returns a borrowed slice `&[u8]` for a live slot or `None` for out-of-bounds/deleted slots.
- `page_delete` — marks a live slot as tombstone `(0, 0)`, updates checksum, and preserves `PageBoundsValid`.
- `page_compact` — packs all live payloads tightly toward byte `4096`, reclaiming deleted space while preserving every slot index and live payload.
- `page_verify_checksum` — verifies magic word and CRC32C checksum over `[8..4096)`.
- `page_update_checksum`, `page_slot_count`, `page_free_end`, `page_is_valid` — verified header/bounds helpers.

## AnTT Specifications & Theorems

- `PageBoundsValid` (`page/specs/Lib.antt`) — ensures `length page ≡ 4096`, valid magic, `16 + 8 * slot_count ≤ free_end ≤ 4096`, `sum_live_lens ≤ 4096 - free_end`, and every slot is either a `(0, 0)` tombstone or contained in `[free_end..4096)`.
- `get_after_insert` (`page/proofs/Lib.antt`) — reading the newly inserted slot returns `Some payload`, and `PageBoundsValid` is preserved.
- `compact_preserves_live` (`page/proofs/Lib.antt` + `page_compact-returns-clause-live`) — every live slot `i < slot_count_of page` survives compaction with an identical payload while `PageBoundsValid` and `verify_checksum_spec` hold.
- Checked cleanly under AnTT with no admitted proofs, unchecked overrides, or custom postulates.

## Build & Test

```bash
bazel build //page:rattle_page //page/cli:page_cli
python3 page/tests/page_dst.py ./bazel-bin/page/cli/page_cli
```

`page/tests/page_dst.py` runs a 500-step randomized fuzz/corruption deterministic simulation test (insert, get, delete, compact, page-full handling, byte-flip/checksum rejection, and post-delete compaction reclamation) against a Python reference model.
