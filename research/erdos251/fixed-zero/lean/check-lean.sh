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
build_prerequisites prime-erasures TailWalk RunTokens RunIndex RunDecode RunCharge MessageCost UnaryVector FiberBound ClosedNumerator
for name in FixedTail FrontBounds ZeroHit FirstDistance OmissionCode SeparatePrefix FinishingMasks BinomialDecay ManyHits SingleOrigin SingleSkip IntegerMargin OneEarly Equivalent ModularTest NaturalCount InsideBlock StripWitness CoveringStrips GridState GapDynamics RowPotential ZeroPressure EscapeTable PressureEquivalence MovingCut OmissionWeight WeightTree WeightedInterval LastOmission FiniteOrders FiniteHeight PointWeight WeightCriterion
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
for name in front_zero jumped front_cap front_min Safe.near Safe.no_far same_letter Safe.prefix_bound Safe.level_size Safe.small_tail Safe.reserve Safe.abundant sufficient pinned single_limit uniform_margin eventually_small eventually_safe zero_iff pinned_iff exact_check count_eq finite_criterion exact_target scaled_cut forced_window strip_excludes simultaneous no_hits state_step state_error path_bounds gap_step price_budget Table.step Table.prefix Table.total Table.bound Table.miss Table.none forced_empty pressure_pinned far_next far_end escape_table ceiling_strict ceiling_bound escape_start pressure_necessary pressure_iff hit_time Table.moving Table.moving_zero gauge_step sharp_odds weight_pos child_compare weighted_tree same_suffix terminal_gauge interval_mass every_front removal small_late order_margin orders_disappear sample_height first_weight eventual_height center_pos center_upper center_limit first_point forced_weight weighted_iff weight_target
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Zero251.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
printf '\nVerified all thirty-four Lean modules.\n'
