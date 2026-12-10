#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the path to the pinned formal-conjectures checkout}" && pwd)
cd "$fc"
if [ ! -f .lake/build/lib/lean/FormalConjectures/ErdosProblems/251.olean ]; then
    lake build FormalConjectures.ErdosProblems.251
fi
deps=$(lake env printenv LEAN_PATH)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects:$deps"
for file in "$src/../remote-prime-block/Remote.lean" \
            "$src/../two-bit-frequency/PhaseArc.lean" \
            "$src/../two-bit-frequency/PrimeArc.lean" \
            "$src/GapExit.lean" "$src/TargetAudit.lean"; do
    name=$(basename "$file" .lean)
    lean --root="$(dirname "$file")" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$objects/$name.olean" "$file"
done
