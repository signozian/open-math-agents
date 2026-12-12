#!/bin/sh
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
export LEAN_PATH="$objects:$deps"
lean --version
prior=$(CDPATH= cd -- "$src/../../window-sieve/lean" && pwd)
mkdir "$objects/OMAReductions"
for name in OMAReductions/R_Erdos251_erdos_251_R3 OneWindow Remote Hybrid WordCore Packets Response Boundary Signal Predictor Alignment
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$objects/$name.olean" "$prior/$name.lean" >"$objects/prerequisite.log" 2>&1 || {
         cat "$objects/prerequisite.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/prerequisite.log"; then exit 1; fi
done
tails=$(CDPATH= cd -- "$src/../../weighted-tails/lean" && pwd)
for name in Amplify Target
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$tails" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$tails/$name.lean" >"$objects/pre.log" 2>&1 || {
         cat "$objects/pre.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/pre.log"; then exit 1; fi
done
for name in Cells Scarcity Local Averages Integrate Transfer Moments PrimeCells Pattern Forecast Mixture Bias
do
    printf '\nChecking %s\n' "$name"
    lean --root="$src" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$src/$name.lean" >"$objects/$name.log" 2>&1 || {
         cat "$objects/$name.log"
         exit 1
    }
    cat "$objects/$name.log"
    if grep -F 'sorryAx' "$objects/$name.log"; then exit 1; fi
done
grep -Fq "'Cell251.finite_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Transfer.log"
grep -Fq "'Cell251.of_raw' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Moments.log"
grep -Fq "'Cell251.target_frequency' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Pattern.log"
grep -Fq "'Cell251.fixed_rule' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Bias.log"
printf '\nVerified all twelve modules. The arithmetic estimate for separation remains open.\n'
