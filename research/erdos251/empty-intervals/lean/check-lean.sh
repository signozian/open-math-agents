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
build_prerequisites average-zero FirstMultiplier ClippedPrice MeanGrid SeparateSum CoverCharge AverageHeight LinearCharge SteepOmissions ManyKeeps SuffixBudget BlockPrice LeastCenter OddCore IntegerSpacing PrefixFamily GeneratingBounds StoppingEnvelope FiniteCover SeparatedPower AimSpread FinalAgreement OpenStrip CoreClasses ProtectedBlock Measurement MeasuredNode FamilyRate LowCostGrid CostClasses ThreeRanges BandDecay SumDecay FirstBands UniformAverage SmallOrders SimultaneousExit AllHorizons MeanZeroCriterion
build_prerequisites punctured-zero PuncturedWord PuncturedTest PrimeCollapse CollapseOrder StableOrder OddTail CollapseCode IntegerIsolation ExactCollapse SlowTails ReturnLaw CompositeReturn CommonRun ModularFiber GateAlgebra CenterColumn PuncturedAverage SieveCoordinate OrderedInsert GateSeparation WindowCrop InsertionSpacing OutsideCount GapThreshold
build_prerequisites exact-residues FinalSymbols OddRun PrefixTranslation PairCode PairError PairLock PairPeriod QuadraticGaps PeriodicTest RequiredResidue QuotientSize PairPopulation PopulationLower PopulationUpper CosetJoin MeshTransfer LiftInterval MasterPhase PrescribedPoint PairFinal
build_prerequisites local-shifts RemoteOrder BinaryLimbs PrimeAccumulator RemoteMasks BillionWindow
build_prerequisites positive-collisions BinaryNeighbors OrbitCrossing PositiveOrbit WordPhase LocalWidth WindowAnnulus ShortReturnTest
build_prerequisites carry-deficit LongRounding UniformBands PrimeFactors SignedRounding PrimeGuard BitTransfer ParityCriterion FourChoices FourCount SixWidths WideRead CarryUpdate CarryMatch RankInterval ZeroScores ExactSaturation FixedZeroRatio
build_prerequisites positive-collisions SignedDefect ExactModulus UnequalWords LateInterval NarrowOrbit SteeredInterval PrimeIntervalTest ObservedWords PrimeTrees PrimeTrail WordSpans ProofTreeA ProofTreeB ProofTreeC ProofTreeD ProofTreeE ProofTreeF RunInnerLeft ExtraPrimes ExtendedTreeA ExtendedTreeB ExtendedTreeC ExtendedTreeD ExtendedTreeE ExtendedTreeF ExtendedTreeG ExtendedTreeH ExtendedTreeI RunExtendA RunExtendB RunExtendC RunExtendD RunExtendE RunExtendF RunExtendG RunExtendH LongRun RankBracket RunInnerRight RunOuterLeft RunOuterRight WitnessArithmetic LocalRanks CertifiedHit EndpointCeiling UpperMultiple ClosedBound
build_prerequisites carry-deficit DualMargin RemoteVisits
build_prerequisites average-zero AnchorStrip AnchorAgreement AnchorLight AnchorBands AnchorTail ClosedAverage ReservedCriterion LaterPositions
build_prerequisites prime-thinning SparseSeries LabelGrowth
for name in HitDenominator TerminalTrace UnionOrders TerminalPacket ShortPacking PacketCosts PacketBalance UnionEstimate PrimeRatio ExceptionalMultiples AnchorAgreement22 GoodRun PullMarker ThinPhase FreeSubinterval PeriodObstruction BlankCriterion FiniteBand SignedException ScaleGrowth CountExceptions ExactOrigin SparseRanges PlaceBand CriticalBlocks FixedWidth PrimeCeiling SeparatedScales RationalScales PairedGaps ErrorTransfer SmallWitness GapPersistence GapRecord LocalRecord JumpLaw Saturation BlockSeparation RowCover SurveyBounds SurveyFloor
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
for name in radial same_fraction hit_multiple sharp_error bits_odd term_scale hit_terminal terminal_integer support_iff same_low high_orders marker_radius band_strict one_denominator real_packet node_apart denom_nodes from_markers from_masks multiple_cost through_denoms choose_step Threshold.lower small_denoms large_denoms packet_max many_packet_le active_packet away_count binomial_point ratio_check ratio_threshold exact_ratio_cap ratio_support short_error common_marker under_same_odd one_progression ClosePoint.quarter ClosePoint.later ClosePoint.agree ClosePoint.shrink ClosePoint.different good_run back_clear back_difference growth remainder unshifted visible close_from_hit all_estimate simultaneous_ranges whole_block get_run polynomial_cost good_blank period_in_interval lower_band_cost period_obstruction blank_irrational blank_iff pinned_origin pinned_blank_iff pinned_bands_iff tail_two finite_below tail_finite finite_one atBand.large atBand.small error_at_marker signed_gap make_exception band_nonempty near_growth potential_double potential_lower potential_upper doubling_bound heightBudget_pos exception_count original_length exact_cost exact_forced empty_exact sparse_ranges atBand.ratio sparse_band sparse_upper wide_growth band_endpoints in_band ordered edited_bound affordable block_length within.member clean_block good_block miss_multiples gap_lower gap_upper closed_gap measured_gap index_bound fourfold terminal_ceiling height_change separated adjacent denominator_of_rational forced_equal ordinary_rational forced_period rational_gap rational_pair ordinary_widths unbounded_pair pinned_pair_iff pinned_bandgap_iff paired_closed paired_measured finite_slack from_empty transfer_near close_cost close_forced gap_avoids no_gap_witness next_width transfer_gap pair_step pair_later cutoff_mono cutoff_twice record_bound record_spec record_lower record_mono record_denominator record_exact gap_less record_iff from_later small_absolute witness_exists Witness.tiny Witness.same jump_law late_cutoff pinned_record_iff rising_full full_rising pinned_full_iff exact_limit dichotomy cheap_height descend_grid block_avoids block_clearance cover_rows Survey.row row_size SurveyRow.excludes precise_hit Survey.excludes Survey.few Survey.full_gap Survey.full_record SurveyRow.later Survey.last Survey.floor Survey.clearance Survey.denominator
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Interval251.$name' depends on axioms:"
done
printf '\nVerified all 41 Lean modules.\n'
