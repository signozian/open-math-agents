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
build_prerequisites local-shifts ShiftWords WindowWidth PulseError IntegerRay CommonPower PulsePeriod AbsentPulses PulseGaps ShiftCensus ExactDisplacement ConsecutiveDrop TailRanges PositiveStep StepMass AverageRule AverageCriterion FirstLabel TriangularCount HeavyLabels TailPredictor LocalNumerator ForecastMargin FixedThree AlignedRequest OrderDifference RemoteOrder BinaryLimbs RemoteMasks PrimeAccumulator BillionWindow
build_prerequisites positive-collisions BinaryNeighbors OrbitCrossing PositiveOrbit WordPhase LocalWidth WindowAnnulus ShortReturnTest SignedDefect ExactModulus UnequalWords LateInterval NarrowOrbit SteeredInterval PrimeIntervalTest ObservedWords PrimeTrees PrimeTrail WordSpans ProofTreeA ProofTreeB ProofTreeC ProofTreeD ProofTreeE ProofTreeF RunInnerLeft ExtraPrimes ExtendedTreeA ExtendedTreeB ExtendedTreeC ExtendedTreeD ExtendedTreeE ExtendedTreeF ExtendedTreeG ExtendedTreeH ExtendedTreeI RunExtendA RunExtendB RunExtendC RunExtendD RunExtendE RunExtendF RunExtendG RunExtendH LongRun RankBracket RunInnerRight RunOuterLeft RunOuterRight WitnessArithmetic LocalRanks CertifiedHit EndpointCeiling UpperMultiple ClosedBound
for name in LongRounding UniformBands PrimeFactors SignedRounding PrimeGuard BitTransfer ParityCriterion FourChoices FourCount SixWidths WideRead CarryUpdate CarryMatch RankInterval ZeroScores ExactSaturation FixedZeroRatio DualMargin RemoteVisits CertifiedDrop OneMultiplier FloorTransfer ParitySlices SliceBalance ChooseHalf TransferMargin AnchorStep CommonWindow GapFibers GapBudget ThinBoundary BalancedTotal CertifiedHalf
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
for name in one_third block_near failed Approx.narrow Approx.same Approx.incompatible good_scales factor_bounds divides_factor Admissible.fermat Admissible.coeff_bounds square_le Admissible.coeff_small read_margin read_odd read_even Admissible.coeff_linear Admissible.tail_bound Admissible.precision Admissible.approximate shift_real Admissible.detect Admissible.reference any_of_full all_moduli row_absent single_iff full_iff nearby_sixth four_points four_multiples bound_preimage four_count many_multipliers Scale.limit Scale.safe terminal_small gap_small Scale.gap_precision radix_pos Scale.close read_value Scale.odd Scale.grid remainder_bound word_step score_eq score_bound Scale.small_target Scale.carry_bound Scale.zero_iff Scale.match_iff menu_size row_size Window.right previous Scale.active Scale.partition Scale.observed_sum Scale.upper Scale.gain base_positive Scale.no_missing Scale.saturated cleared_factor rational_saturation basic_scale strong_law gain_drops drop_iff gain_iff protect Protected.separation Protected.at_rank Protected.next_visit protected_word whole_range certified_gain certified_drop total_observed choose_one Scale.at_grid Gain.strict certified_strict strict_iff swap_strips cut_complement cut_step cut_bound read_sides odd_cut count_cut HalfStep.side HalfStep.balance half_crossing half_step positive_error transfer_error travel anchor_numbers anchor_scale shift_cost protected_lower protected_upper combine_errors travel_half location common_window sum_twins total_copies regroup copy_squares copy_square small_values gaps_total endpoint_sum Window.total_limit small_total Window.many_twins Window.weight early_total Window.boundary Level.point deviation_sum boundary_sum Level.deviation Level.within half_ratio certified_half
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Carry251.$name' depends on axioms:"
done
printf '\nVerified all 33 Lean modules.\n'
