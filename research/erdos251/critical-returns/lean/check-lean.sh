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
build_prerequisites principal-quotients PeriodicBits PrimeBitmap BitmapFold
build_prerequisites window-sieve Remote
build_prerequisites principal-quotients OrderedPrimeFold ReadPrime SmallCombination ShortFraction PriceRange OddSaw SawEnergy ShiftedSaw ReciprocalSaw BackwardSaw HalfDigits PulseGap OneQuotient ErrorRatio DigitRun PulseControl RunControl ReverseRun InitialPulse TwoArguments ClosedChord ChordTotals EveryArc PairArc ExcessArc BlockProduct PackedQuotients
build_prerequisites prime-erasures UnaryVector TailWalk RunTokens RunIndex RunDecode RunCharge MessageCost FiberBound ClosedNumerator
build_prerequisites fixed-zero FixedTail
build_prerequisites principal-quotients EndSigns EndpointTest WordData TruePrefix PanelCost PackedRun PanelData ClosedPrice DoubleData ClosedDouble ClosedCounts SharpCounts
build_prerequisites fixed-zero FrontBounds ZeroHit FirstDistance OmissionCode SeparatePrefix FinishingMasks BinomialDecay ManyHits SingleOrigin SingleSkip IntegerMargin OneEarly Equivalent ModularTest NaturalCount InsideBlock StripWitness CoveringStrips GridState GapDynamics RowPotential ZeroPressure MovingCut OmissionWeight WeightTree WeightedInterval LastOmission FiniteOrders FiniteHeight PointWeight WeightCriterion
build_prerequisites critical-grid CubicSigns WeightSlopes SquareWeight SquareTree GridSum LatticeMass GridBudget BranchMass CutGrid DyadicEscape GridIdentity CommonShift FiveCuts Amplification OddCollapse CommonOrder Coalescence SparseWitness EighthPower PartitionLoss
build_prerequisites average-zero FirstMultiplier
build_prerequisites principal-quotients ReturnCount RigidPacking ReturnProfile ReturnMax ReturnSigns BoxMaximum ExactZero PrimitiveReturn SharedReturn ArithmeticInput
for name in CriticalArc StripIndex LinePoint CriticalLevels ArcEndpoints EdgeCounts EndpointShifts EndpointTotals LastLevel ExactTimes FirstExcess OpenMargin StrictOpen RationalMargin CriticalBox PinnedArc OpenSupremum UniqueMaximum ReflectedPrice PriceJump ThreeErrors ShortTriple PackingPairs OriginEnvelope PriceEnvelope EveryLength PrimeEnvelope TwoLargeJumps NearEquality FareyTime PositivePoint FareyShape FareySlope FareyResidual FareyUpper FareyOptimum TerminalRate SupremumValue FactorFloor RateInterval DecimalGuard DecimalData JumpIdentity OpenLimit TrueRatios WindowBoundary IntervalOptimum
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
if grep -h 'depends on axioms' "$objects"/*.log | grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
for name in Critical.small Critical.shear Critical.level_eq line_exists line_unique Critical.half Critical.of_half Critical.make Critical.onto Critical.coordinates Critical.injective level_zero Critical.level_mono Critical.origin Critical.positive Critical.card closed_iff half_iff Critical.exclusive Critical.strict_exclusive Critical.closed Critical.opened Critical.initial Critical.initial_miss exact_iff Critical.zero_touch Critical.exact_late Critical.right_shift Critical.left_shift Critical.right_late Critical.upper_count Critical.lower_count Critical.complete Critical.return_levels Critical.closed_on_return aligned rational_count irrational_count Critical.before Critical.band Critical.two Critical.first_excess Critical.criterion number_floor predicted Critical.open_margin Critical.aligned_hit omit_last Critical.strict Critical.near_open Critical.integral_margin Critical.scaled_margin primitive from_signs box_signs pinned_critical standard_critical pinned_two_iff pinned_first below_denominator pinned_range Critical.rate_gap Critical.approach Critical.rate_upper Critical.supremum pinned_open_iff Critical.isolate Critical.unique_max Critical.jump reflected reflect_closed reflect_open upper_price negative_primitive reflected_jump jump_box first_part determinant_bound short_determinant triple_short Spans.subset pack_positive joint_spans joint_envelope initial_envelope room Separated.hit LowPrice.frequencies lower_count price_iff LowPrice.uniform LowPrice.all_if_hit standard_price pinned_price standard_radii pinned_radii sharp_standard sharp_pinned standard_large pinned_large jump_bits jump_double standard_jump pinned_jump LowPrice.no_zero Critical.sandwich Critical.no_exception pinned_measured farey_exists cleared FareyTime.unit_error FareyTime.coordinates Critical.late Critical.positive_time Critical.positive_period add_point Critical.early FareyTime.far slope_fits slope_identity quotient_controls zero_correction positive_case negative_case farey_upper copy_slope FareyTime.maximizers FareyTime.maximum terminal_hit terminal_count terminal_best Critical.rational_peak exists_rate Critical.least Critical.ceiling Critical.tight Critical.unattained Critical.factor_iff pinned_factor_iff factor_floor low_reflect best_reflect supremum_interval boxed_rate critical_upper decimal_guard reflected_factor first_arc second_arc first_digits second_digits pinned_ratio_iff profile_peak Jump.identity Critical.positive_rate best_closed_upper best_open_upper open_above smaller_capture rate_order strict_order left_limit jump_positive prime_digits pinned_digits pinned_jump_iff small_neighborhood Boundary.lower Boundary.attained Boundary.forces standard_boundary doubled_boundary boundary_same boundary_size standard_denominator pinned_denominator extended_two_values
do
    grep -hF "'Return251.$name' " "$objects"/*.log | grep -Eq ' depends on axioms: | does not depend on any axioms$'
done
printf '\nVerified all 47 Lean modules.\n'
