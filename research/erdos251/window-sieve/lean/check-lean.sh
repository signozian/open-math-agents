#!/bin/sh
# Use a clean module output directory and the dependencies of formal-conjectures.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the path to the pinned formal-conjectures checkout}" && pwd)
cd "$fc"
if [ -e .git ]; then
    actual=$(git rev-parse HEAD)
    if [ "$actual" != "9097e2f90e66d2f6244209cb1c07f7120d17ec53" ]; then
        printf '%s\n' "Unexpected revision of formal-conjectures: $actual" >&2
        exit 1
    fi
fi
if [ ! -f .lake/build/lib/lean/FormalConjectures/ErdosProblems/251.olean ]; then
    lake build FormalConjectures.ErdosProblems.251
fi
deps=$(lake env printenv LEAN_PATH)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
mkdir "$objects/OMAReductions"
export LEAN_PATH="$objects:$deps"
lean --version
for name in OMAReductions/R_Erdos251_erdos_251_R3 OneWindow Remote Hybrid WordCore Packets \
            Response Boundary LowerBound GrowingBit Signal Predictor Alignment Dichotomy Audit
do
    printf '\nChecking %s\n' "$name"
    lean --root="$src" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$src/$name.lean" >"$objects/check.log" 2>&1 || {
         cat "$objects/check.log"
         exit 1
    }
    cat "$objects/check.log"
    if grep -F 'sorryAx' "$objects/check.log"; then
        exit 1
    fi
done
# Printed axioms for the composed theorem must have the standard list.
grep -Fq "'Audit251.one_window' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/check.log"
printf '\nVerified all modules and the composed conditional theorem.\n'
