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
build_prerequisites average-zero AnchorStrip AnchorAgreement AnchorLight AnchorBands AnchorTail ClosedAverage ReservedCriterion
build_prerequisites empty-intervals HitDenominator TerminalTrace UnionOrders TerminalPacket ShortPacking PacketCosts PacketBalance UnionEstimate PrimeRatio ExceptionalMultiples AnchorAgreement22 GoodRun PullMarker ThinPhase FreeSubinterval PeriodObstruction BlankCriterion FiniteBand ExactOrigin
for name in LongBand IntegerEdge LiteralSteps ShortEdges EdgeProducts AdmissibleEdge FourRows RatioFrame FrameSeed ExactPower NoInfiniteFrame StartFrame FramePropagation ProjectiveExit BandHeight BandCriterion SegmentWords FourthIndex PowerDemand DistantBound DurationBound FiniteStrip FrozenStrip CoveringPair PhaseNet RationalArc EveryPhase SweepCriterion TestedColumns LatticeColumns StripPrice HalfOpenArc ArcAverage ArcShift ArcRange ExactOffsets RelativeRate RationalPermutation BlockApprox BlockCount BlockList BlockRate MeasuredRate TwoPairs SharpDuration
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
for name in size_pos length_pos Point.cancel lift_multiple failure_point det_eval det_sign det_zero height_mono height_large step_error edge_error unroll bits_step increment reference_strict rise_bound scale_pos short_step index_eval delta_eval delta_positive full_three delta_height denom_product edge_positive edge_height product_margin half_integer exact_product late_height Link.error Link.weak Link.magnitude Link.word Link.product cleared_four four_rows Frame.diff Frame.regular Frame.extend sameRatio.positive make_frame dyadic_forced dyadic_price Frame.coeff_eval Frame.high_cost ref_limits basic_price Point.close Point.bound Frame.price Frame.impossible ref_grid witness_grid start_frame Tracked.ratio Tracked.weak Tracked.around Tracked.no_increase Tracked.constant unedited_near Tracked.limit Tracked.excludes positive_exit size_bound cap_bound band_budget inner_shift outer_shift grid_blocks rational_stop positive_irrational pinned_band_iff span_word span_odd span_pos short_word shifted_word odd_cancel_power Frame.preserves remote_eq power_demand frame_demand distant_error distant_main distant_bound duration Strip.weak Strip.ratio Strip.around Strip.follow Strip.reach Strip.equal_step Strip.frozen frozen_window independent.ne coefficients even_round rounded_linear parity_cover half_pos height_four narrow.price Net.translate Net.observed residue_choice rational_mesh approximation GridApprox.reduced GridApprox.tracks wide_length GridApprox.move GridApprox.circle sweeping tracking_exit blocked_center sweep_iff remainder_eval small.narrow tested.net tested.sweep survey_interval sufficient Residue.advance combination_valid area_step area_change extract_pair tracked_error expense_at_end long_strip_price mod_injective grid_bounds arc_count arc_sum_nat arc_sum arc_shift arc_back Dense.up Dense.down int_length Dense.ceiling Dense.floor precise.horizontal precise.vertical Precision.dense halfLength_eq margin_bound mesh_cost sample_range normalized_rate rotation_image arc_integer adjusted_arc exact_mesh centered_shift larger_arc smaller_arc block_upper block_lower extent_nonneg visit_shift visit_split block_list certified.slope product_expectation Decomposition.rate samples_eq parity_estimate RateChecks.uniform RateChecks.both pair_divisor adjacent_main adjacent_cost Strip.sharp Strip.sharp_equal Strip.sharp_constant
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Projective251.$name' depends on axioms:"
done
printf '\nVerified all 45 Lean modules.\n'
