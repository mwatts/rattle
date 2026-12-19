#!/bin/sh
# Run from rattle/ on ARM Linux. Supply the generated manifest to test self-hosting too.
set -efu
compiler=${1:?supply the Linux compiler path}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
libs=core,os,access,heap,global,alloc,std

echo keep > "$work/output"
if "$compiler" verdict --crate-name test --output "$work/output" dummy 2>"$work/error"; then
    exit 1
fi
grep -q 'no AnTT prover' "$work/error"
test "$(cat "$work/output")" = keep
if "$compiler" build --crate-name test --output "$work/output" test=dummy 2>"$work/error"; then
    exit 1
fi
grep -q -- '--unproved' "$work/error"

suite() {
    RATTLE="$compiler" bootstrap/macos/build_linux.sh linux_arm64_suite \
        bootstrap/macos/tests/linux_arm64_suite/src/main.rt "$work/suite" --threads 4 "$@"
    RATTLE_ARM64_TEST=verified_ok "$work/suite" alpha beta42
}
suite --baseline
suite -O3 --whole-program --no-fallback

if [ "$#" = 2 ]; then
    # The manifest contains one relative crate specification per line.
    set -- build --unproved --threads 6 --library-crates "$libs" --crate-name rattle $(cat "$2")
    "$compiler" "$@" --output "$work/stage2"
    chmod +x "$work/stage2"
    "$work/stage2" "$@" --output "$work/stage3"
    cmp "$compiler" "$work/stage2"
    cmp "$work/stage2" "$work/stage3"
    echo 'All three Linux compilers are byte-for-byte identical.'
fi
