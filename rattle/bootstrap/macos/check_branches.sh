#!/bin/sh
# From rattle/, use the host compiler's default target and the actual backend module.
set -eu
compiler=${1:?supply the native compiler path}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$compiler" build --unproved --baseline --crate-name branches --output "$work/branches" \
    --library-crates core core=library/core/src/lib.rt \
    arm64=compiler/backend/arm64/src/arm64.rt,core \
    branches=bootstrap/macos/tests/branches/main.rt,core,arm64
chmod +x "$work/branches"
"$work/branches"
echo 'B and BL passed for all 67,108,864 signed word offsets.'
