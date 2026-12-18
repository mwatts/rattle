#!/usr/bin/env python3
"""500-step randomized bank-transfer crash DST harness for tx_cli."""

import os
import random
import subprocess
import sys
import tempfile


TOTAL_SUPPLY = 10_000
NUM_ACCOUNTS = 10
INIT_BALANCE = 1000


def run_cli(cli_bin, args, expect_code=0):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != expect_code:
        raise AssertionError(
            f"tx_cli {args} exited {proc.returncode} (expected {expect_code}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_dump(stdout):
    pairs = {}
    prev_key = None
    for line in stdout.splitlines():
        if "=" not in line:
            raise AssertionError(f"malformed dump line: {line!r}")
        k, v = line.split("=", 1)
        if prev_key is not None and k <= prev_key:
            raise AssertionError(f"dump not strictly sorted/distinct: {prev_key!r} then {k!r}")
        prev_key = k
        pairs[k] = v
    return pairs


def parse_frames(raw):
    frames = []
    pos = 0
    while pos + 8 <= len(raw):
        flen = int.from_bytes(raw[pos : pos + 4], "little")
        if pos + 8 + flen > len(raw):
            break
        frames.append((pos, pos + 8 + flen))
        pos += 8 + flen
    return frames, pos


def check_supply(state, label):
    assert len(state) == NUM_ACCOUNTS, f"{label}: expected {NUM_ACCOUNTS} accounts, got {state}"
    total = sum(int(v) for v in state.values())
    assert total == TOTAL_SUPPLY, f"{label}: total supply {total} != {TOTAL_SUPPLY} ({state})"


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/tx/cli/tx_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"tx_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    accounts = [f"acct{i}" for i in range(NUM_ACCOUNTS)]
    total_steps = 500

    with tempfile.TemporaryDirectory(prefix="rattle_tx_dst_") as tmpdir:
        db_path = os.path.join(tmpdir, "bank.wal")
        crash_path = os.path.join(tmpdir, "crash.wal")

        # 1. Atomically initialize 10 accounts x 1000 = 10,000 in a single WAL transaction.
        init_ops = [f"put:{acct}:{INIT_BALANCE}" for acct in accounts]
        commit_out = run_cli(cli_bin, ["commit", db_path, *init_ops])
        assert commit_out.startswith("committed ops=10 "), commit_out

        oracle = {acct: INIT_BALANCE for acct in accounts}
        history = [{acct: str(INIT_BALANCE) for acct in accounts}]

        with open(db_path, "rb") as f:
            init_raw = f.read()
        init_frame_len = len(init_raw)

        # Verify atomic all-or-nothing initialization across every torn prefix of frame 0.
        for cut in range(init_frame_len):
            with open(crash_path, "wb") as f:
                f.write(init_raw[:cut])
            torn_init = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
            assert torn_init == {}, f"partial init frame survived at cut={cut}: {torn_init}"

        # Verify bit-flip in frame 0 rolls back atomically to empty store.
        corrupt_init = bytearray(init_raw)
        corrupt_init[init_frame_len // 2] ^= 0x40
        with open(crash_path, "wb") as f:
            f.write(corrupt_init)
        assert parse_dump(run_cli(cli_bin, ["dump", crash_path])) == {}

        # 2. Verify explicit invalid/noop rejections leave state untouched.
        out_inv = run_cli(cli_bin, ["transfer", db_path, "acct0", "acct1", "notanumber"], expect_code=1)
        assert "rejected invalid_amount" in out_inv, out_inv
        out_noop = run_cli(cli_bin, ["transfer", db_path, "acct0", "acct0", "50"])
        assert "rejected noop" in out_noop, out_noop
        out_zero = run_cli(cli_bin, ["transfer", db_path, "acct0", "acct1", "0"])
        assert "rejected noop" in out_zero, out_zero
        out_over = run_cli(cli_bin, ["transfer", db_path, "acct0", "acct1", str(INIT_BALANCE + 1)])
        assert "rejected insufficient_balance" in out_over, out_over
        assert parse_dump(run_cli(cli_bin, ["dump", db_path])) == history[-1]

        # 3. Verify arbitrary multi-op commit + del + atomic rollback on scratch log.
        scratch_path = os.path.join(tmpdir, "scratch.wal")
        run_cli(cli_bin, ["commit", scratch_path, "put:a:10", "put:b:20", "put:c:30"])
        run_cli(cli_bin, ["commit", scratch_path, "del:b", "put:a:15"])
        assert parse_dump(run_cli(cli_bin, ["dump", scratch_path])) == {"a": "15", "c": "30"}
        assert run_cli(cli_bin, ["get", scratch_path, "b"]).strip() == "NOT_FOUND"
        assert run_cli(cli_bin, ["get", scratch_path, "a"]).strip() == "15"

        counts = {
            "transfer_ok": 0,
            "transfer_rejected": 0,
            "get": 0,
            "crash_truncate": 0,
            "crash_bitflip": 0,
        }

        # 4. Run 500 randomized bank-transfer & crash fault-injection steps.
        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.60:
                src = rng.choice(accounts)
                dst = rng.choice(accounts)
                if rng.random() < 0.15:
                    amount = rng.randint(1001, 2000)
                else:
                    amount = rng.randint(1, 300)
                out = run_cli(cli_bin, ["transfer", db_path, src, dst, str(amount)]).strip()
                if src == dst or amount == 0:
                    assert out == "rejected noop", (step, out)
                    counts["transfer_rejected"] += 1
                elif oracle[src] < amount:
                    assert out == "rejected insufficient_balance", (step, out)
                    counts["transfer_rejected"] += 1
                else:
                    assert out == f"transferred amount={amount}", (step, out)
                    oracle[src] -= amount
                    oracle[dst] += amount
                    assert sum(oracle.values()) == TOTAL_SUPPLY
                    history.append({acct: str(oracle[acct]) for acct in accounts})
                    counts["transfer_ok"] += 1

            elif choice < 0.72:
                acct = rng.choice(accounts)
                got = run_cli(cli_bin, ["get", db_path, acct]).strip()
                assert got == str(oracle[acct]), f"step {step} get({acct}): got {got!r}, expected {oracle[acct]}"
                counts["get"] += 1

            elif choice < 0.86:
                with open(db_path, "rb") as f:
                    raw = f.read()
                cut = rng.randint(init_frame_len, len(raw))
                with open(crash_path, "wb") as f:
                    f.write(raw[:cut])
                recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                check_supply(recovered, f"step {step} crash_truncate(cut={cut})")
                assert recovered in history, (
                    f"step {step} crash_truncate(cut={cut}) produced non-atomic state {recovered}"
                )
                counts["crash_truncate"] += 1

            else:
                with open(db_path, "rb") as f:
                    raw = bytearray(f.read())
                frames, consumed = parse_frames(raw)
                assert consumed == len(raw)
                assert len(frames) == len(history), (len(frames), len(history))
                if len(frames) > 1:
                    target_idx = rng.randrange(1, len(frames))
                    fstart, fend = frames[target_idx]
                    flip_at = rng.randrange(fstart, fend)
                    raw[flip_at] ^= 0x40
                    with open(crash_path, "wb") as f:
                        f.write(raw)
                    recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                    check_supply(recovered, f"step {step} crash_bitflip(frame={target_idx}@{flip_at})")
                    assert recovered == history[target_idx - 1], (
                        f"step {step} bitflip frame={target_idx}@{flip_at}: "
                        f"got {recovered}, expected {history[target_idx - 1]}"
                    )
                else:
                    # Bitflip on frame 0 rolls back atomically to empty store
                    fstart, fend = frames[0]
                    flip_at = rng.randrange(fstart, fend)
                    raw[flip_at] ^= 0x40
                    with open(crash_path, "wb") as f:
                        f.write(raw)
                    recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                    assert recovered == {}, recovered
                counts["crash_bitflip"] += 1

        # 5. Final full restart & dump invariant check.
        final_dump = parse_dump(run_cli(cli_bin, ["dump", db_path]))
        check_supply(final_dump, "final_dump")
        assert final_dump == history[-1], (final_dump, history[-1])

    print(
        f"bank_dst OK: {total_steps} steps passed "
        f"(transfer_ok={counts['transfer_ok']}, transfer_rejected={counts['transfer_rejected']}, "
        f"get={counts['get']}, crash_truncate={counts['crash_truncate']}, "
        f"crash_bitflip={counts['crash_bitflip']}, total_supply={TOTAL_SUPPLY})"
    )


if __name__ == "__main__":
    main()
