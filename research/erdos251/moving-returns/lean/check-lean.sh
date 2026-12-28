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
build_prerequisites principal-quotients PeriodicBits PrimeBitmap BitmapFold OrderedPrimeFold ReadPrime WordData TruePrefix SmallCombination ShortFraction PriceRange OddSaw SawEnergy ShiftedSaw ReciprocalSaw BackwardSaw HalfDigits PulseGap OneQuotient ErrorRatio DigitRun PulseControl RunControl ReverseRun InitialPulse TwoArguments ClosedChord ChordTotals EveryArc PairArc ExcessArc BlockProduct PackedQuotients
build_prerequisites prime-erasures UnaryVector TailWalk RunTokens RunIndex RunDecode RunCharge MessageCost FiberBound ClosedNumerator
build_prerequisites fixed-zero FixedTail
build_prerequisites principal-quotients EndSigns EndpointTest PanelCost PackedRun PanelData ClosedPrice DoubleData ClosedDouble ClosedCounts SharpCounts
build_prerequisites fixed-zero FrontBounds ZeroHit FirstDistance OmissionCode SeparatePrefix FinishingMasks BinomialDecay ManyHits SingleOrigin SingleSkip IntegerMargin OneEarly Equivalent ModularTest NaturalCount InsideBlock StripWitness CoveringStrips GridState GapDynamics RowPotential ZeroPressure MovingCut OmissionWeight WeightTree WeightedInterval LastOmission FiniteOrders FiniteHeight PointWeight WeightCriterion
build_prerequisites critical-grid CubicSigns WeightSlopes SquareWeight SquareTree GridSum LatticeMass GridBudget BranchMass CutGrid DyadicEscape GridIdentity CommonShift FiveCuts Amplification OddCollapse CommonOrder Coalescence SparseWitness EighthPower PartitionLoss
build_prerequisites average-zero FirstMultiplier
build_prerequisites principal-quotients ReturnCount RigidPacking ReturnProfile ReturnMax ReturnSigns BoxMaximum ExactZero
for name in MovingPoint SameSlope JumpSign MovingTrace JumpBounds JumpIndices FlatInterval AlternateJump ChangeData JumpSequence FirstWeight SwitchEvent SwitchLimit MovingEscape PrimeDeparture GapBudget26 GuardedGap GapDeparture26 ResidueWidth PinnedGrid26 ScanBits PeakBits OrbitBox CriticalPeak26 PathCheck AdjacentBarrier RaisedBound WaitingBound HeightPath PathProof RunnerUp26 Minimax26 EarlyRoute1 EarlyRoute2 EarlyRoute3 EarlyRoute4 EarlyRoute5 EarlyRoute6 EarlyRoute7 EarlyRoute8 EarlyRoute9 EarlyRoute10 EarlyRoute11 EarlyPath LateRoute1 LateRoute2 LateRoute3 LateRoute4 LateRoute5 LateRoute6 LatePath UpperPaths ExactCeiling MarkerCount MarkerSweep MarkerBest PrimeWordGuard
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
for name in Point.real_pos Point.reduce Point.exact Point.identity Point.follows Point.follow_errors oriented_of_bounds Oriented.balance Trace.dpos Trace.qpos Trace.hpos Trace.cost Trace.ratio Trace.sign Trace.balance Trace.flat Trace.inject Trace.old_large Trace.new_large Trace.odd_old Trace.move Trace.eventually_small Trace.more Trace.at_index Trace.index_step Trace.increasing Trace.between Trace.factors Trace.small_factors Trace.alternate Trace.coefficient Trace.atChange Change.bpos Change.cpos Change.error Change.sharp Trace.stream Stream.height Stream.residual Stream.unit Stream.decline Stream.large_now Stream.large Stream.single Stream.positive Stream.stable Stream.unstable Stream.switch Stream.entry Stream.exit_height Stream.exit_unit Stream.exit_cost Stream.impossible Trace.impossible failure orbit_irrational infinitely_often rational_zero moving_iff same_integer gap_phase gap_iff pinned_escape gap_bound guard_length clear_real off_by_tail separated_clear clear_no_zero absence pinned_finite linear_test nearest grid_iff pinned_grid pinned_decision any_false all_true not_constant scan unequal orbit_box half_strip slice_bound peak_bounds peak_other peak_eq peak_here singleton exterior barrier lower_barrier endpoint_low upper_return Witness.join Route.join Route.rise Route.wait Route.nil sound scanInner inner_unequal quarter_strip inner_bound innerPeak_bounds innerPeak_other innerPeak_eq innerPeak_here compare_values unique_value force_at separated_peaks EarlyRoute1.checked EarlyRoute2.checked EarlyRoute3.checked EarlyRoute4.checked EarlyRoute5.checked EarlyRoute6.checked EarlyRoute7.checked EarlyRoute8.checked EarlyRoute9.checked EarlyRoute10.checked EarlyRoute11.checked earlyPath LateRoute1.checked LateRoute2.checked LateRoute3.checked LateRoute4.checked LateRoute5.checked LateRoute6.checked latePath unit_upper switched_upper before_switch exact_switch sizes after_switch exact_height digits_of digits_first digits_second Markers.insert_in Markers.insert_out Markers.monotone Markers.flat Markers.vacant Markers.replace Markers.cons_iff Markers.before Markers.exact_step Markers.optimum_iff enough bounded_label loose_tail tail_rec tail_forward long_guard
do
    grep -hF "'Parity251.$name' " "$objects"/*.log | grep -Eq ' depends on axioms: | does not depend on any axioms$'
done
printf '\nVerified all 57 Lean modules.\n'
