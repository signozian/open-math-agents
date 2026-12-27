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
build_prerequisites fixed-zero FixedTail FrontBounds ZeroHit FirstDistance OmissionCode SeparatePrefix FinishingMasks BinomialDecay ManyHits SingleOrigin SingleSkip IntegerMargin OneEarly Equivalent ModularTest NaturalCount InsideBlock StripWitness CoveringStrips GridState GapDynamics RowPotential ZeroPressure EscapeTable PressureEquivalence MovingCut OmissionWeight WeightTree WeightedInterval LastOmission FiniteOrders FiniteHeight PointWeight WeightCriterion
build_prerequisites critical-grid CubicSigns WeightSlopes SquareWeight SquareTree GridSum LatticeMass GridBudget BranchMass CutGrid DyadicEscape GridIdentity CommonShift FiveCuts Amplification
build_prerequisites punctured-zero PuncturedWord PuncturedTest ModularFiber GateAlgebra CenterColumn OrderedInsert GateSeparation WindowCrop InsertionSpacing OutsideCount PrimeCollapse CollapseOrder StableOrder OddTail CollapseCode IntegerIsolation ExactCollapse SlowTails ReturnLaw CompositeReturn CommonRun PuncturedAverage SieveCoordinate GapThreshold
build_prerequisites exact-residues FinalSymbols OddRun PrefixTranslation PairCode PairError PairLock PairPeriod QuadraticGaps PeriodicTest RequiredResidue QuotientSize PairPopulation PopulationLower PopulationUpper CosetJoin MeshTransfer LiftInterval MasterPhase PrescribedPoint PairFinal
for name in ShiftWords WindowWidth PulseError IntegerRay CommonPower PulsePeriod AbsentPulses PulseGaps ShiftCensus ExactDisplacement ConsecutiveDrop TailRanges PositiveStep StepMass AverageRule AverageCriterion FirstLabel TriangularCount HeavyLabels TailPredictor LocalNumerator ForecastMargin FixedThree AlignedRequest OrderDifference RemoteOrder BinaryLimbs RemoteMasks PrimeAccumulator BillionWindow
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
for name in cancel_common accepted_pulse linear_regular Regular.grows polynomial_cut den_pos residual_identity Regular.loss Regular.near Regular.certify Near.rigid Near.cross relative_den lock overlap den_grid Regular.period Regular.recurrence no_unbounded Regular.absent Bands.denies Regular.supply Regular.pinned pulse_iff dyadic_pulse_iff mem_entries valid.bound live_pulse empty_of_irrational census_iff shift_identity exact_iff exact_implies_rational Regular.exact_test clean_prefix dropped_run interval_shift positive_difference shift_le lookahead far_bound size_compare step_of_grid positive_step total_step excess_card step_valid average_step few_missing full_failure exclusion displacement_iff deficiency_iff Test.agree Test.recover Test.residue Test.low triangular mass_bound heavy_bound test_identity test_of_shift test_exact append_from entire_prefix recover_rest Test.transfer first_test same_observation live_fixed Frequent.supply shift_three_forward shift_three_iff restored request_iff request_both odd_clearance add_anchor subtract_counts orders_pulse observe_differences adjacent_dyadic later_integer NoReturn.forbid NoReturn.period billion_period separate apart_of_interval separated_codes multiply_front NoReturn.masks billion_masks rounded acc_bound acc_limb from_codes lower_rank window_consequence
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'LocalShift251.$name' depends on axioms:"
done
printf '\nVerified all thirty Lean modules.\n'
