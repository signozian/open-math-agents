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
for name in OMAReductions/R_Erdos251_erdos_251_R3 OneWindow Remote Hybrid WordCore Packets Response Boundary Signal Predictor Alignment GrowingBit
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$objects/$name.olean" "$prior/$name.lean" >"$objects/prerequisite.log" 2>&1 || {
         cat "$objects/prerequisite.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/prerequisite.log"; then exit 1; fi
done
previous=$(CDPATH= cd -- "$src/../../one-gap/lean" && pwd)
lean --root="$previous" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/Future.olean" "$previous/Future.lean"
for name in WindowCode Crossing WordGroups WordMean StableWord WordExit WordPivot FiveCounts FiveIntervals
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
if grep -E '(error:|warning:|sorryAx)' "$objects"/*.log; then exit 1; fi
if grep -h 'depends on axioms' "$objects"/*.log | grep -vF '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
grep -Fq "'Window251.weighted_code' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/WordMean.log"
grep -Fq "'Window251.weighted_stability' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/FiveIntervals.log"
grep -Fq "'Window251.pivot_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/WordPivot.log"
printf '\nVerified all nine Lean modules.\n'
