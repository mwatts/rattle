# Rattle Bootstrap Monitor

A Rich terminal dashboard (`check_rattle.py`) for monitoring a long-running Rattle compiler bootstrap (`rattle/bootstrap.sh`) either over SSH or on the local machine.

## Requirements

- [uv](https://docs.astral.sh/uv/) (runs the PEP 723 script with `rich>=13.9` automatically)
- `ssh` (when using `--host`) and `tmux` (optional, for live session detection and `--attach`)

## Usage

Monitor a remote host over SSH:

```bash
./check_rattle.py --host my-build-box
./check_rattle.py --host my-build-box --watch
./check_rattle.py --host my-build-box --attach
```

Monitor a bootstrap running on the local machine:

```bash
./check_rattle.py --local
./check_rattle.py --local --watch --interval 10
```

Custom paths and tmux session name:

```bash
./check_rattle.py --host my-build-box \
  --remote-dir ~/src/rattle \
  --log-path ~/logs/bootstrap.log \
  --done-path ~/logs/bootstrap.done \
  --tmux-session rattle-build
```

## Options

| Flag | Default | Description |
| --- | --- | --- |
| `--host HOST` | — | SSH host to monitor (mutually exclusive with `--local`) |
| `--local` | `false` | Run collector locally without SSH |
| `--remote-dir DIR` | `~/rattle` | Rattle repository root on target host |
| `--log-path PATH` | `~/bootstrap.log` | Bootstrap log file path on target host |
| `--done-path PATH` | `~/bootstrap.done` | Exit-code marker file path on target host |
| `--tmux-session NAME` | `bootstrap` | `tmux` session name checked for running state / `--attach` |
| `--watch`, `-w` | `false` | Refresh automatically in a loop |
| `--interval`, `-i` | `15` | Refresh interval in seconds |
| `--attach`, `-a` | `false` | Attach to the live `tmux` session |

## What It Tracks

- **Stage 0–5 status & artifact timestamps** (`cargo/release/antt`, `stage1/bootstrap`, `stage2..5/rattle`)
- **Live Stage 1 sub-phases**: `syntax`, `names`, `MIR` batch progress (`Mir*.antt`), `assembling`, and `finalizing`
- **Stage 2–5 crate counts** parsed from the bootstrap log
- **Rolling ETA & overall progress bar**
- **Host resources** (memory, root disk usage, load average, CPU count, uptime) and **top CPU processes**
- **Log tail** (last 12 lines of the bootstrap log)
