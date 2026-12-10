#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the path to the pinned formal-conjectures checkout}" && pwd)
prior="$src/../remote-prime-block"
cd "$fc"
if [ ! -f .lake/build/lib/lean/FormalConjectures/ErdosProblems/251.olean ]; then
    lake build FormalConjectures.ErdosProblems.251
fi
deps=$(lake env printenv LEAN_PATH)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects:$deps"
lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/Remote.olean" "$prior/Remote.lean"
for module in PhaseArc PrimeArc; do
    lean --root="$src" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/$module.olean" "$src/$module.lean"
done
