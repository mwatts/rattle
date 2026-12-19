#!/bin/sh
# Compile one Rattle program with the bundled standard library on ARM Linux.
set -eu
if [ "$#" -lt 3 ]; then
    echo "usage: $0 CRATE SOURCE OUTPUT [build options]" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/../../.." && pwd)
lib=$root/rattle/library
crate=$1
source=$2
output=$3
shift 3
"${RATTLE:-$root/build/linux-arm64/rattle}" build --unproved --crate-name "$crate" \
    --output "$output" "$@" --library-crates core,os,access,heap,global,alloc,std \
    "core=$lib/core/src/lib.rt" "os=$lib/os/src/lib.rt,core" \
    "global=$lib/global/src/lib.rt,core" "access=$lib/access/src/lib.rt,core,os" \
    "alloc=$lib/alloc/src/lib.rt,core,global" "heap=$lib/heap/src/lib.rt,core,os,access,alloc" \
    "std=$lib/std/src/lib.rt,core,os,access,heap,global,alloc" "$crate=$source,core,os,std"
chmod +x "$output"
