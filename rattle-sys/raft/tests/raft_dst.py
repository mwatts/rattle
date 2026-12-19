#!/usr/bin/env python3
"""500-step multi-node partition/reorder/crash DST for rattle_raft."""

import random
import subprocess
import sys


class RefNode:
    def __init__(self):
        self.term = 0
        self.voted_for = 0
        self.commit_index = 0
        self.log = []  # [(term, cmd), ...]

    def request_vote(self, cand_term, cand_id, last_idx, last_term):
        if cand_term < self.term:
            return False
        if cand_term > self.term:
            self.term = cand_term
            self.voted_for = 0
        my_idx = len(self.log)
        my_term = self.log[-1][0] if self.log else 0
        utd = (last_term > my_term) or (last_term == my_term and last_idx >= my_idx)
        if utd and (self.voted_for == 0 or self.voted_for == cand_id):
            self.voted_for = cand_id
            return True
        return False

    def append_entries(self, leader_term, prev_idx, prev_term, entries):
        if leader_term < self.term:
            return False
        if leader_term > self.term:
            self.term = leader_term
            self.voted_for = 0
        if prev_idx > 0:
            if prev_idx > len(self.log):
                return False
            if self.log[prev_idx - 1][0] != prev_term:
                return False
        self.log = list(self.log[:prev_idx]) + list(entries)
        return True

    def advance_commit(self, leader_commit):
        target = min(leader_commit, len(self.log))
        if target > self.commit_index:
            self.commit_index = target
        return self.commit_index

    def state_str(self):
        parts = [f"TERM {self.term} VOTE {self.voted_for} COMMIT {self.commit_index} LEN {len(self.log)}"]
        for t, c in self.log:
            parts.append(f"{t}:{c}")
        return " ".join(parts)


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    nodes = [RefNode() for _ in range(5)]
    votes_by_term = {}  # (node_id, term) -> cand_id
    counts = {"vote": 0, "append": 0, "commit": 0, "crash": 0, "partition_skip": 0}

    proc = subprocess.Popen(
        [cli_path],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    def send(cmd: str) -> str:
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(cmd + "\n")
        proc.stdin.flush()
        line = proc.stdout.readline()
        if not line:
            stderr = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"CLI exited early on {cmd!r}: {stderr}")
        return line.strip()

    try:
        for step in range(steps):
            # Simulate a transient network partition periodically.
            partition = set()
            if step % 25 < 6:
                partition = {4, 5}

            op = rng.choices(["vote", "append", "commit", "crash"], weights=[35, 35, 20, 10])[0]
            nid = rng.randint(1, 5)
            node = nodes[nid - 1]
            if nid in partition and op != "crash":
                counts["partition_skip"] += 1
                continue

            if op == "vote":
                prev_term = node.term
                cand_term = max(1, node.term + rng.choice([-1, 0, 0, 1]))
                cand_id = rng.randint(1, 5)
                last_idx = rng.randint(0, len(node.log) + 2)
                last_term = rng.randint(0, cand_term)
                want_ok = node.request_vote(cand_term, cand_id, last_idx, last_term)
                got = send(f"VOTE {nid} {cand_term} {cand_id} {last_idx} {last_term}")
                want = f"{'GRANTED' if want_ok else 'DENIED'} TERM {node.term} VOTE {node.voted_for}"
                assert got == want, f"step {step}: VOTE mismatch got={got!r} want={want!r}"
                assert node.term >= prev_term, f"step {step}: term decreased"
                if want_ok:
                    key = (nid, node.term)
                    if key in votes_by_term:
                        assert votes_by_term[key] == cand_id, f"step {step}: election safety violated!"
                    votes_by_term[key] = cand_id
                counts["vote"] += 1
            elif op == "append":
                prev_term = node.term
                leader_term = max(1, node.term + rng.choice([-1, 0, 0, 1]))
                prev_idx = rng.randint(node.commit_index, len(node.log) + 1)
                if prev_idx == 0:
                    prev_t = 0
                elif prev_idx <= len(node.log) and rng.random() < 0.75:
                    prev_t = node.log[prev_idx - 1][0]
                else:
                    prev_t = rng.randint(0, leader_term + 1)
                cnt = rng.randint(0, 3)
                entries = [(leader_term, rng.randint(1, 999)) for _ in range(cnt)]
                old_prefix = list(node.log[:prev_idx])
                want_ok = node.append_entries(leader_term, prev_idx, prev_t, entries)
                ent_str = " ".join(f"{t} {c}" for t, c in entries)
                cmd = f"APPEND {nid} {leader_term} {prev_idx} {prev_t} {cnt}" + (f" {ent_str}" if ent_str else "")
                got = send(cmd)
                want = f"{'OK' if want_ok else 'REJECT'} TERM {node.term} LEN {len(node.log)}"
                assert got == want, f"step {step}: APPEND mismatch got={got!r} want={want!r}"
                assert node.term >= prev_term
                if want_ok:
                    assert node.log[:prev_idx] == old_prefix, f"step {step}: log prefix violated!"
                counts["append"] += 1
            elif op == "commit":
                prev_commit = node.commit_index
                lc = rng.randint(0, len(node.log) + 2)
                want_ci = node.advance_commit(lc)
                got = send(f"COMMIT {nid} {lc}")
                assert got == f"COMMIT {want_ci}", f"step {step}: COMMIT mismatch got={got!r}"
                assert want_ci >= prev_commit, f"step {step}: commit decreased"
                assert want_ci <= len(node.log), f"step {step}: commit past log end"
                counts["commit"] += 1
            else:
                node.commit_index = 0
                got = send(f"CRASH {nid}")
                want = f"RESTARTED TERM {node.term} VOTE {node.voted_for} LEN {len(node.log)}"
                assert got == want, f"step {step}: CRASH mismatch got={got!r}"
                counts["crash"] += 1

            # Cross-check full serialized node state every 10 steps.
            if step % 10 == 0:
                got_s = send(f"STATE {nid}")
                want_s = node.state_str()
                assert got_s == want_s, f"step {step}: STATE mismatch got={got_s!r} want={want_s!r}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"raft_dst OK: {steps} steps passed "
        f"(vote={counts['vote']}, append={counts['append']}, commit={counts['commit']}, "
        f"crash={counts['crash']}, partition_skip={counts['partition_skip']}, "
        f"terms_voted={len(votes_by_term)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-raft_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
