# rattle_vfs

Verified in-memory virtual filesystem (inode & directory table) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `vfs/src/lib.rt` are marked `#[total]`:

- `vfs_init(fs)` — clears all directory entries.
- `vfs_create(fs, name, data)` — inserts `(name, data)` if `name` does not already exist.
- `vfs_lookup(fs, name)` — returns `Some(data)` if present, else `None`.
- `vfs_write(fs, name, data)` — overwrites the payload of existing file `name`.
- `vfs_unlink(fs, name)` — removes `name` from the directory table.

## Verified Theorems (`vfs/proofs/Lib.antt`)

- `unique_filenames_create`, `unique_filenames_unlink` — preserve `NoDupNames`.
- `lookup_after_create` — `lookup_spec (fs ++ [ (name, data) ]) name ≡ Some data`.
- `unlink_removes_entry` — `lookup_spec (unlink_spec name fs) name ≡ None`.
- `other_files_preserved_create`, `other_files_preserved_unlink` — unrelated files are untouched.

## Build & Test

```bash
bazel build //vfs:rattle_vfs //vfs/cli:vfs_cli
python3 vfs/tests/vfs_dst.py ./bazel-bin/vfs/cli/vfs_cli
```
