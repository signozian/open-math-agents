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
build_prerequisites prime-erasures UnaryVector
build_prerequisites window-sieve Remote
build_prerequisites prime-erasures TailWalk RunTokens RunIndex RunDecode RunCharge MessageCost FiberBound ClosedNumerator
build_prerequisites fixed-zero FixedTail FrontBounds ZeroHit FirstDistance OmissionCode SeparatePrefix FinishingMasks BinomialDecay ManyHits SingleOrigin SingleSkip IntegerMargin OneEarly Equivalent ModularTest NaturalCount InsideBlock StripWitness CoveringStrips GridState GapDynamics RowPotential ZeroPressure MovingCut OmissionWeight WeightTree WeightedInterval LastOmission FiniteOrders FiniteHeight PointWeight WeightCriterion
build_prerequisites critical-grid CubicSigns WeightSlopes SquareWeight SquareTree GridSum LatticeMass GridBudget BranchMass CutGrid DyadicEscape GridIdentity CommonShift FiveCuts Amplification OddCollapse CommonOrder Coalescence SparseWitness EighthPower PartitionLoss
build_prerequisites punctured-zero PuncturedWord PuncturedTest PrimeCollapse CollapseOrder StableOrder OddTail CollapseCode IntegerIsolation ExactCollapse SlowTails ReturnLaw CompositeReturn CommonRun ModularFiber GateAlgebra CenterColumn PuncturedAverage SieveCoordinate OrderedInsert GateSeparation WindowCrop InsertionSpacing OutsideCount GapThreshold
build_prerequisites exact-residues FinalSymbols OddRun PrefixTranslation PairCode PairError PairLock PairPeriod QuadraticGaps PeriodicTest RequiredResidue QuotientSize PairPopulation PopulationLower PopulationUpper CosetJoin MeshTransfer LiftInterval MasterPhase PrescribedPoint PairFinal
build_prerequisites local-shifts RemoteOrder BinaryLimbs PrimeAccumulator RemoteMasks BillionWindow
build_prerequisites positive-collisions BinaryNeighbors OrbitCrossing PositiveOrbit WordPhase LocalWidth WindowAnnulus ShortReturnTest
build_prerequisites carry-deficit LongRounding UniformBands PrimeFactors SignedRounding PrimeGuard BitTransfer ParityCriterion FourChoices FourCount SixWidths WideRead CarryUpdate CarryMatch RankInterval ZeroScores ExactSaturation FixedZeroRatio
build_prerequisites positive-collisions SignedDefect ExactModulus UnequalWords LateInterval NarrowOrbit SteeredInterval PrimeIntervalTest ObservedWords PrimeTrees PrimeTrail WordSpans ProofTreeA ProofTreeB ProofTreeC ProofTreeD ProofTreeE ProofTreeF RunInnerLeft ExtraPrimes ExtendedTreeA ExtendedTreeB ExtendedTreeC ExtendedTreeD ExtendedTreeE ExtendedTreeF ExtendedTreeG ExtendedTreeH ExtendedTreeI RunExtendA RunExtendB RunExtendC RunExtendD RunExtendE RunExtendF RunExtendG RunExtendH LongRun RankBracket RunInnerRight RunOuterLeft RunOuterRight WitnessArithmetic LocalRanks CertifiedHit EndpointCeiling UpperMultiple ClosedBound
build_prerequisites carry-deficit DualMargin RemoteVisits
for name in FirstMultiplier ClippedPrice MeanGrid SeparateSum CoverCharge AverageHeight LinearCharge SteepOmissions ManyKeeps SuffixBudget BlockPrice LeastCenter OddCore IntegerSpacing PrefixFamily GeneratingBounds StoppingEnvelope FiniteCover SeparatedPower AimSpread FinalAgreement OpenStrip CoreClasses ProtectedBlock Measurement MeasuredNode FamilyRate LowCostGrid CostClasses ThreeRanges BandDecay SumDecay FirstBands UniformAverage SmallOrders SimultaneousExit AllHorizons MeanZeroCriterion AnchorStrip AnchorAgreement AnchorLight AnchorBands AnchorTail ClosedAverage ReservedCriterion LaterPositions OuterBudget InfiniteSparse IndividualCharge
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
for name in first_sep packed clip_gain cost_gain clock_bound total average_le separated_sum has_charge cover_weight start_total cap_ceiling finite_half prefix_half prefix_high boost_total cost_total linear_total paid_card more_kept step_price cost_progress budget_floor keep_many walk_segment four_keeps suffix_bound gap_expansion lower_fee distance_to_aim close_aim least_clears clear_node_iff node_core core_divides same_core cleared_equal cleared_product clean_power clears.far per_prefix kept_inter kept_family part_three part_two keep_cut early_size late_size roof_sum collect reaches unfinished one_row payment separated_power farey_apart same_apart narrow_apart node_error final_error final_agree horizon_cap near_fresh two_fresh strip_agree routes route_agree few_agree two_parts real_dist guard_excludes ends light_strip past_twos large_core match_block count_groups ceiling_grid exp_cost single_block address_count light_rate high_cost_rate light_heavy low_range middle_range upper_range decay_step decay_seed middle_seed upper_seed sum_decay middle_compare upper_compare bin_lower cost_by_band due_small due_middle due_large expense_room due_tail reciprocal_sum uniform_average scaled_aim bounded_gone many_error final_cut all_first_grow tail_only decay_below uniform_of_irrational rational_cost uniform_iff pinned_average_iff anchor_exists block_tail near_anchor far_below anchor_kept anchor_denominator anchor_agree locked_row locked_light locked_range sub_due charge_locked second_seed restricted_tail reserved_total reserved_reciprocal per_mask reserved_upper closed_average empty_cost reserved_iff pinned_reserved_iff closed_unedited shifted_walk complete_walk measured_ceiling free_slot clear_before no_near_marker sparse_infinite sparse_finite all_suffixes every_hit_expensive exponential_individual individual
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Average251.$name' depends on axioms:"
done
printf '\nVerified all 49 Lean modules.\n'
