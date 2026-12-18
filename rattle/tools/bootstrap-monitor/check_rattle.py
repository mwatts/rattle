#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "rich>=13.9",
# ]
# ///
"""Rich status dashboard for the Rattle compiler bootstrap.

Usage:
    ./check_rattle.py --host <ssh-host>           # one-shot remote dashboard
    ./check_rattle.py --host <ssh-host> --watch   # live refresh every 15s (Ctrl-C to exit)
    ./check_rattle.py --host <ssh-host> --attach  # attach to live tmux session (Ctrl-b d to detach)
    ./check_rattle.py --local                     # inspect a bootstrap running on this machine
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

from rich import box
from rich.console import Console
from rich.panel import Panel
from rich.table import Table
from rich.text import Text

console = Console()

# Stages from rattle/bootstrap.sh with rough baseline durations (minutes) on a 16-core x86-64 host.
# Used only for ETA estimates on pending/in-progress stages; completed stages use exact timestamps.
STAGES = [
    {
        "num": 0,
        "name": "Build AnTT",
        "desc": "Cargo release build of the AnTT proof assistant",
        "est_min": 18,
    },
    {
        "num": 1,
        "name": "Stage 1 Bootstrap",
        "desc": "AnTT checks Theorem.antt & interprets reference compiler",
        "est_min": 100,
    },
    {
        "num": 2,
        "name": "Stage 2 Full Compiler",
        "desc": "Stage 1 compiles full compiler + prover + AnTT image",
        "est_min": 55,
    },
    {
        "num": 3,
        "name": "Stage 3 Dev Build",
        "desc": "Stage 2 rebuilds compiler (fast enough for O3)",
        "est_min": 35,
    },
    {
        "num": 4,
        "name": "Stage 4 O3 Build",
        "desc": "Profile-guided O3 build of the full compiler",
        "est_min": 45,
    },
    {
        "num": 5,
        "name": "Stage 5 Repro Check",
        "desc": "Second O3 build — must match Stage 4 byte-for-byte",
        "est_min": 45,
    },
]

COLLECTOR_SCRIPT = r"""
import datetime as dt
import json, os, re, subprocess, sys, time
from pathlib import Path

remote_dir = Path(sys.argv[1]).expanduser()
log_path = Path(sys.argv[2]).expanduser()
done_path = Path(sys.argv[3]).expanduser()
tmux_session = sys.argv[4]
build_dir = remote_dir / "rattle" / "build"

def run(cmd):
    try:
        return subprocess.check_output(cmd, shell=True, text=True, stderr=subprocess.DEVNULL).strip()
    except Exception:
        return ""

state = "stopped"
exit_code = None
if done_path.exists():
    raw = done_path.read_text().strip()
    exit_code = int(raw) if raw.isdigit() else -1
    state = "success" if exit_code == 0 else "failed"
elif subprocess.run(["tmux", "has-session", "-t", tmux_session], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
    state = "running"

log_text = log_path.read_text(errors="replace") if log_path.exists() else ""
lines = log_text.splitlines()

start_iso = None
end_iso = None
current_stage = None
stage0_dur = None
names_count = 0
syntax_line = ""
for line in lines:
    if line.startswith("=== START "):
        m = re.search(r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)", line)
        if m:
            start_iso = m.group(1)
    elif line.startswith("=== END "):
        m = re.search(r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)", line)
        if m:
            end_iso = m.group(1)
    elif re.match(r"^Stage [0-5]$", line.strip()):
        current_stage = int(line.strip().split()[-1])
    elif line.strip().startswith("Finished `release`") and stage0_dur is None:
        m = re.search(r"in (.+)$", line.strip())
        if m:
            stage0_dur = m.group(1)
    elif line.startswith("syntax:"):
        syntax_line = line.strip()
    elif line.startswith("names:"):
        names_count += 1

def mtime(p):
    try:
        return p.stat().st_mtime
    except Exception:
        return None

# Artifact markers for stage completion timestamps
artifacts = {
    0: build_dir / "cargo" / "release" / "antt",
    1: build_dir / "stage1" / "bootstrap",
    2: build_dir / "stage2" / "rattle",
    3: build_dir / "stage3" / "rattle",
    4: build_dir / "stage4" / "rattle",
    5: build_dir / "stage5" / "rattle",
}
final_bin = build_dir / "rattle"
stage_done_ts = {}
for n, p in artifacts.items():
    t = mtime(p)
    if t:
        stage_done_ts[str(n)] = t

stage1_crates_path = build_dir / "stage1" / "bootstrap.crates"
stage1_total_crates = 0
if stage1_crates_path.exists():
    stage1_total_crates = sum(1 for _ in stage1_crates_path.open())

# Live Stage 1 sub-phase telemetry
mir_total = 0
mir_done = 0
stage1_subphase = ""
for line in lines:
    m = re.match(r"^MIR:\s*(\d+)\s+batches", line.strip())
    if m:
        mir_total = int(m.group(1))
work_src = build_dir / "stage1" / "bootstrap.work" / "src"
if work_src.exists():
    try:
        for entry in os.scandir(work_src):
            nm = entry.name
            if nm.startswith("Mir") and nm.endswith(".antt") and nm[3:-5].isdigit():
                mir_done += 1
    except Exception:
        pass
work_dir = build_dir / "stage1" / "bootstrap.work"
if (work_dir / "made").exists() or (work_dir / "uncompiled").exists():
    stage1_subphase = "finalizing"
elif (work_dir / "statics").exists() or (work_src / "Whole.antt").exists():
    stage1_subphase = "assembling"
elif mir_total > 0:
    stage1_subphase = "mir"
elif names_count > 0:
    stage1_subphase = "names"
elif syntax_line:
    stage1_subphase = "syntax"

# Also track crate count for Stage 2-5
stage_log_crates = {}
cur_s = None
for line in lines:
    if re.match(r"^Stage [0-5]$", line.strip()):
        cur_s = int(line.strip().split()[-1])
    elif cur_s in (2, 3, 4, 5) and re.match(r"^  [a-z0-9_]+$", line):
        stage_log_crates[str(cur_s)] = stage_log_crates.get(str(cur_s), 0) + 1

stage_start_ts = {}
# Stage 0 starts at build start; Stage 1 starts right around bootstrap.crates creation
if start_iso:
    stage_start_ts["0"] = dt.datetime.strptime(start_iso, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc).timestamp()
if stage1_crates_path.exists():
    t = mtime(stage1_crates_path)
    if t:
        stage_start_ts["1"] = t

# System metrics
mem_total_kb = mem_avail_kb = 0
meminfo = Path("/proc/meminfo")
if meminfo.exists():
    for ln in meminfo.read_text().splitlines():
        if ln.startswith("MemTotal:"):
            mem_total_kb = int(ln.split()[1])
        elif ln.startswith("MemAvailable:"):
            mem_avail_kb = int(ln.split()[1])

st = os.statvfs("/")
disk_total_gb = (st.f_blocks * st.f_frsize) / (1024**3)
disk_free_gb = (st.f_bavail * st.f_frsize) / (1024**3)

loadavg_path = Path("/proc/loadavg")
if loadavg_path.exists():
    load_avg = " ".join(loadavg_path.read_text().split()[:3])
else:
    load_avg = " ".join(f"{x:.2f}" for x in os.getloadavg())

uptime_path = Path("/proc/uptime")
uptime_s = float(uptime_path.read_text().split()[0]) if uptime_path.exists() else 0.0
nproc = os.cpu_count() or 1

procs_raw = run("ps -eo pid,pcpu,pmem,etime,comm --sort=-pcpu | sed -n '2,6p'")
if not procs_raw:
    procs_raw = run("ps -eo pid,pcpu,pmem,etime,comm -r | sed -n '2,6p'")
procs = []
for ln in procs_raw.splitlines():
    parts = ln.split(None, 4)
    if len(parts) == 5:
        procs.append({"pid": parts[0], "cpu": parts[1], "mem": parts[2], "etime": parts[3], "cmd": parts[4]})

print(json.dumps({
    "now_ts": time.time(),
    "state": state,
    "exit_code": exit_code,
    "start_iso": start_iso,
    "end_iso": end_iso,
    "current_stage": current_stage,
    "stage0_dur": stage0_dur,
    "stage_done_ts": stage_done_ts,
    "stage_start_ts": stage_start_ts,
    "syntax_line": syntax_line,
    "names_count": names_count,
    "stage1_total_crates": stage1_total_crates,
    "mir_done": mir_done,
    "mir_total": mir_total,
    "stage1_subphase": stage1_subphase,
    "stage_log_crates": stage_log_crates,
    "final_bin_bytes": final_bin.stat().st_size if final_bin.exists() else None,
    "mem_used_gb": (mem_total_kb - mem_avail_kb) / (1024**2),
    "mem_total_gb": mem_total_kb / (1024**2),
    "disk_used_gb": disk_total_gb - disk_free_gb,
    "disk_total_gb": disk_total_gb,
    "load_avg": load_avg,
    "uptime_s": uptime_s,
    "nproc": nproc,
    "procs": procs,
    "tail": lines[-12:],
}))
"""


def fmt_local(ts: float | None, short: bool = False) -> str:
    if not ts:
        return "—"
    dt = datetime.fromtimestamp(ts, tz=timezone.utc).astimezone()
    return dt.strftime("%-I:%M %p") if short else dt.strftime("%-I:%M:%S %p %Z")


def fmt_dur(seconds: float | None) -> str:
    if seconds is None or seconds < 0:
        return "—"
    s = int(round(seconds))
    h, rem = divmod(s, 3600)
    m, sec = divmod(rem, 60)
    if h:
        return f"{h}h {m:02d}m"
    if m:
        return f"{m}m {sec:02d}s"
    return f"{sec}s"


def fmt_bar(frac: float, width: int = 16) -> Text:
    frac = max(0.0, min(1.0, frac))
    filled = int(round(frac * width))
    t = Text()
    t.append("█" * filled, style="bold green" if frac >= 1 else "bold cyan")
    t.append("░" * (width - filled), style="dim")
    return t


def parse_iso(iso: str | None) -> float | None:
    if not iso:
        return None
    return datetime.strptime(iso, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp()


def fetch_status(
    host: str | None,
    local: bool,
    remote_dir: str,
    log_path: str,
    done_path: str,
    tmux_session: str,
) -> dict:
    if local:
        cmd = ["python3", "-", remote_dir, log_path, done_path, tmux_session]
    else:
        assert host is not None
        remote_cmd = (
            f"python3 - {shlex.quote(remote_dir)} {shlex.quote(log_path)} "
            f"{shlex.quote(done_path)} {shlex.quote(tmux_session)}"
        )
        cmd = ["ssh", "-o", "ConnectTimeout=8", "-o", "BatchMode=yes", host, remote_cmd]

    res = subprocess.run(
        cmd,
        input=COLLECTOR_SCRIPT,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        label = "collector" if local else "ssh"
        raise RuntimeError(res.stderr.strip() or f"{label} exited {res.returncode}")
    return json.loads(res.stdout)


def render_dashboard(data: dict, target_label: str, log_path: str) -> None:
    now_ts = data["now_ts"]
    start_ts = parse_iso(data["start_iso"])
    end_ts = parse_iso(data["end_iso"])
    state = data["state"]
    cur = data["current_stage"]
    done_ts = {int(k): v for k, v in data["stage_done_ts"].items()}
    stage_start_ts = {int(k): v for k, v in data["stage_start_ts"].items()}

    # Header status badge
    if state == "success":
        badge = Text(" ● SUCCESS ", style="bold white on green")
    elif state == "failed":
        badge = Text(f" ● FAILED (rc={data['exit_code']}) ", style="bold white on red")
    elif state == "running":
        badge = Text(" ● RUNNING ", style="bold black on bright_cyan")
    else:
        badge = Text(" ● STOPPED ", style="bold white on yellow")

    elapsed = (end_ts or now_ts) - start_ts if start_ts else None

    header = Text()
    header.append_text(badge)
    header.append("  host: ", style="dim")
    header.append(target_label, style="bold white")
    header.append("   started: ", style="dim")
    header.append(fmt_local(start_ts), style="white")
    header.append("   elapsed: ", style="dim")
    header.append(fmt_dur(elapsed), style="bold yellow")
    header.append("   checked: ", style="dim")
    header.append(datetime.now().strftime("%I:%M:%S %p"), style="dim")

    console.print(Panel(header, title="[bold magenta]Rattle Compiler Bootstrap[/bold magenta]", border_style="magenta", box=box.ROUNDED))

    # Phases table (top and center, responsive to terminal width)
    wide = console.width >= 105
    table = Table(
        title="[bold]Bootstrap Phases[/bold]",
        box=box.ROUNDED,
        header_style="bold bright_white",
        expand=True,
        show_lines=False,
    )
    table.add_column("Phase", no_wrap=True)
    table.add_column("Status", width=11, no_wrap=True)
    table.add_column("Done / ETA", no_wrap=True)
    table.add_column("Time", justify="right", no_wrap=True)
    if wide:
        table.add_column("Notes", ratio=1)

    # Calculate rolling ETA cursor starting from now
    eta_cursor = now_ts
    prev_done_ts = start_ts

    total_est_remaining_s = 0.0
    completed_count = 0

    for st in STAGES:
        n = st["num"]
        is_done = n in done_ts or (cur is not None and n < cur) or state == "success"
        is_active = (not is_done) and state == "running" and cur == n
        is_failed_here = (not is_done) and state == "failed" and cur == n

        comp_ts = done_ts.get(n)
        st_start = stage_start_ts.get(n) or prev_done_ts
        label = f"[bold]{n} · {st['name']}[/bold]" if (is_done or is_active) else f"[dim]{n} · {st['name']}[/dim]"

        if is_done:
            completed_count += 1
            status = Text("✔ Done", style="bold green")
            when = Text(fmt_local(comp_ts, short=True) if comp_ts else "Done", style="green")
            dur_str = fmt_dur(comp_ts - st_start) if (comp_ts and st_start) else (data["stage0_dur"] if n == 0 and data["stage0_dur"] else "—")
            if comp_ts:
                prev_done_ts = comp_ts
            note = f"AnTT ready ({data['stage0_dur']})" if (n == 0 and data["stage0_dur"]) else st["desc"]
        elif is_active:
            status = Text("▸ Running", style="bold bright_cyan")
            est_s = st["est_min"] * 60
            spent_s = (now_ts - st_start) if st_start else 0
            rem_s = max(5 * 60, est_s - spent_s)
            eta_cursor += rem_s
            total_est_remaining_s += rem_s
            when = Text(f"ETA ~{fmt_local(eta_cursor, short=True)}", style="cyan")
            dur_str = fmt_dur(spent_s)
            if n == 1:
                sp = data.get("stage1_subphase", "")
                if sp == "mir" and data.get("mir_total"):
                    md, mt = data["mir_done"], data["mir_total"]
                    pct = md / mt * 100
                    note = f"MIR {md}/{mt} ({pct:.1f}%) • then assemble"
                    if not wide:
                        label = f"[bold]{n} · {st['name']}[/bold] [dim](MIR {md}/{mt})[/dim]"
                elif sp == "assembling":
                    note = "assembling stage1/bootstrap via verified backend"
                    if not wide:
                        label = f"[bold]{n} · {st['name']}[/bold] [dim](assembling)[/dim]"
                elif sp == "finalizing":
                    note = "checking uncompiled list & writing binary"
                elif data["stage1_total_crates"]:
                    pct = data["names_count"] / data["stage1_total_crates"] * 100
                    note = f"names {data['names_count']}/{data['stage1_total_crates']} ({pct:.0f}%)"
                    if not wide:
                        label = f"[bold]{n} · {st['name']}[/bold] [dim]({data['names_count']}/{data['stage1_total_crates']})[/dim]"
                else:
                    note = st["desc"]
            elif n in (2, 3, 4, 5) and str(n) in data.get("stage_log_crates", {}):
                cnt = data["stage_log_crates"][str(n)]
                note = f"{cnt} crates compiled • {st['desc']}"
            else:
                note = st["desc"]
        elif is_failed_here:
            status = Text("✖ Failed", style="bold red")
            when = Text(fmt_local(end_ts, short=True), style="red")
            dur_str = fmt_dur((end_ts or now_ts) - st_start) if st_start else "—"
            note = st["desc"]
        else:
            status = Text("○ Pending", style="dim")
            est_s = st["est_min"] * 60
            eta_cursor += est_s
            total_est_remaining_s += est_s
            when = Text(f"ETA ~{fmt_local(eta_cursor, short=True)}", style="dim")
            dur_str = f"~{st['est_min']}m"
            note = Text(st["desc"], style="dim")

        if wide:
            table.add_row(label, status, when, dur_str, note)
        else:
            table.add_row(label, status, when, dur_str)

    console.print(table)

    # Overall summary bar
    summary = Text()
    total_est = sum(s["est_min"] for s in STAGES)
    done_weight = 0.0
    for st in STAGES:
        n = st["num"]
        if n in done_ts or (cur is not None and n < cur) or state == "success":
            done_weight += st["est_min"]
        elif state == "running" and cur == n:
            st_start = stage_start_ts.get(n) or start_ts or now_ts
            spent_min = max(0.0, (now_ts - st_start) / 60.0)
            done_weight += min(st["est_min"] * 0.95, spent_min)
    overall_frac = done_weight / total_est if total_est else 0.0

    summary.append("Overall ", style="bold")
    summary.append_text(fmt_bar(overall_frac, 22))
    summary.append(f" {overall_frac * 100:3.0f}%  ", style="bold white")
    summary.append(f"({completed_count}/{len(STAGES)} stages)", style="dim")
    if state == "running":
        summary.append("  •  ETA ", style="dim")
        summary.append(f"~{fmt_local(eta_cursor, short=True)}", style="bold bright_cyan")
        summary.append(f" ({fmt_dur(total_est_remaining_s)} left)", style="cyan")
    elif state == "success" and data["final_bin_bytes"]:
        mb = data["final_bin_bytes"] / (1024**2)
        summary.append(f"  •  build/rattle ({mb:.1f} MiB)", style="bold green")
    console.print(Panel(summary, border_style="cyan" if state == "running" else "green", box=box.ROUNDED, padding=(0, 1)))

    # System resources + Top CPU (side by side if wide, stacked if narrow)
    sys_tbl = Table(box=box.SIMPLE_HEAD, expand=True, title="[bold]Host Resources[/bold]")
    sys_tbl.add_column("Metric", style="dim", width=8, no_wrap=True)
    sys_tbl.add_column("Usage", width=16, no_wrap=True)
    sys_tbl.add_column("Detail", no_wrap=True)

    mem_frac = data["mem_used_gb"] / data["mem_total_gb"] if data["mem_total_gb"] else 0
    disk_frac = data["disk_used_gb"] / data["disk_total_gb"] if data["disk_total_gb"] else 0
    sys_tbl.add_row("Memory", fmt_bar(mem_frac, 14), f"{data['mem_used_gb']:.1f} / {data['mem_total_gb']:.1f} GiB")
    sys_tbl.add_row("Disk /", fmt_bar(disk_frac, 14), f"{data['disk_used_gb']:.1f} / {data['disk_total_gb']:.1f} GiB")
    sys_tbl.add_row("Load", Text(data["load_avg"], style="bold yellow"), f"{data['nproc']} CPUs • up {fmt_dur(data['uptime_s'])}")

    proc_tbl = Table(box=box.SIMPLE_HEAD, expand=True, title="[bold]Top CPU Processes[/bold]")
    proc_tbl.add_column("PID", style="dim", justify="right", width=7, no_wrap=True)
    proc_tbl.add_column("CPU%", style="bold cyan", justify="right", width=6, no_wrap=True)
    proc_tbl.add_column("MEM%", justify="right", width=6, no_wrap=True)
    proc_tbl.add_column("Time", style="dim", justify="right", width=8, no_wrap=True)
    proc_tbl.add_column("Command", no_wrap=True)
    for p in data["procs"]:
        proc_tbl.add_row(p["pid"], p["cpu"], p["mem"], p["etime"], p["cmd"])

    if wide:
        grid = Table.grid(expand=True, padding=(0, 1))
        grid.add_column(ratio=1)
        grid.add_column(ratio=1)
        grid.add_row(
            Panel(sys_tbl, border_style="blue", box=box.ROUNDED),
            Panel(proc_tbl, border_style="blue", box=box.ROUNDED),
        )
        console.print(grid)
    else:
        console.print(Panel(sys_tbl, border_style="blue", box=box.ROUNDED))
        console.print(Panel(proc_tbl, border_style="blue", box=box.ROUNDED))

    # Recent log output
    tail_text = "\n".join(data["tail"]) if data["tail"] else "(no log output yet)"
    console.print(Panel(Text(tail_text, style="bright_white"), title=f"[bold]Recent {log_path}[/bold]", border_style="dim", box=box.ROUNDED))


def main() -> int:
    parser = argparse.ArgumentParser(description="Rich status dashboard for the Rattle compiler bootstrap.")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--host", help="SSH host to monitor")
    target.add_argument("--local", action="store_true", help="Run collector locally without SSH")
    parser.add_argument("--remote-dir", default="~/rattle", help="Rattle repository root on target host (default: ~/rattle)")
    parser.add_argument("--log-path", default="~/bootstrap.log", help="Bootstrap log file path on target host (default: ~/bootstrap.log)")
    parser.add_argument("--done-path", default="~/bootstrap.done", help="Bootstrap exit-code marker path on target host (default: ~/bootstrap.done)")
    parser.add_argument("--tmux-session", default="bootstrap", help="tmux session name on target host (default: bootstrap)")
    parser.add_argument("--watch", "-w", action="store_true", help="Refresh automatically")
    parser.add_argument("--interval", "-i", type=int, default=15, help="Refresh interval in seconds (default: 15)")
    parser.add_argument("--attach", "-a", action="store_true", help="Attach to the live tmux session")
    args = parser.parse_args()

    if args.attach:
        if args.local:
            os.execvp("tmux", ["tmux", "attach", "-t", args.tmux_session])
        else:
            os.execvp("ssh", ["ssh", "-t", args.host, f"tmux attach -t {shlex.quote(args.tmux_session)}"])

    target_label = "localhost" if args.local else args.host

    if args.watch:
        try:
            while True:
                console.clear()
                try:
                    data = fetch_status(
                        args.host,
                        args.local,
                        args.remote_dir,
                        args.log_path,
                        args.done_path,
                        args.tmux_session,
                    )
                    render_dashboard(data, target_label, args.log_path)
                except Exception as exc:
                    console.print(Panel(f"[bold red]UNREACHABLE:[/bold red] {exc}", border_style="red"))
                console.print(f"[dim]Refreshing every {args.interval}s — press Ctrl-C to stop[/dim]")
                time.sleep(args.interval)
        except KeyboardInterrupt:
            return 0
    else:
        try:
            data = fetch_status(
                args.host,
                args.local,
                args.remote_dir,
                args.log_path,
                args.done_path,
                args.tmux_session,
            )
            render_dashboard(data, target_label, args.log_path)
            return 0
        except Exception as exc:
            console.print(Panel(f"[bold red]UNREACHABLE:[/bold red] {exc}", border_style="red"))
            return 1


if __name__ == "__main__":
    raise SystemExit(main())
