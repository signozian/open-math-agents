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
build_prerequisites() {
    prior=$(CDPATH= cd -- "$src/../../$1/lean" && pwd)
    shift
    for name in "$@"
    do
        printf 'Building prerequisite %s\n' "$name"
        lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/$name.olean" "$prior/$name.lean"
    done
}
build_prerequisites window-sieve Remote
build_prerequisites short-history CirclePhase
build_prerequisites position-thresholds WeightedExtension ExactMarginal AlignedScore
build_prerequisites position-reports MaskAverage MaskCylinder MaskCharacters
for name in EditCount SparseSeries MatchedTails LabelGrowth StabilityBudget EditStability CriticalRate DeletionWord FiniteGram WeightedBlocks GramThreshold BandedVariance WindowCenter CommonChoice PairAttenuation FreshProduct RieszEstimate StretchCount BandAssembly GreedyTree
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
if grep -h 'depends on axioms' "$objects"/*.log | grep -vE '\[propext, (Classical.choice, )?Quot.sound\]'; then exit 1; fi
for name in Schedule.near Schedule.label_log Schedule.sum_cost Schedule.grid_stability critical critical_pinned change adjacent weighted_blocks centered_energy choose_centered fresh_product riesz_count assemble greedy_step
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Thin251.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
printf '\nVerified all twenty Lean modules.\n'
