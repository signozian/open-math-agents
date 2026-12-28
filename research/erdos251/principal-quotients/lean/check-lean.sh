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
build_prerequisites prime-erasures UnaryVector TailWalk RunTokens RunIndex RunDecode RunCharge MessageCost FiberBound ClosedNumerator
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
build_prerequisites empty-intervals HitDenominator TerminalTrace UnionOrders TerminalPacket ShortPacking PacketCosts PacketBalance UnionEstimate PrimeRatio ExceptionalMultiples AnchorAgreement22 GoodRun PullMarker ThinPhase FreeSubinterval PeriodObstruction BlankCriterion FiniteBand SignedException
build_prerequisites average-zero LaterPositions
build_prerequisites empty-intervals ScaleGrowth CountExceptions ExactOrigin SparseRanges PlaceBand CriticalBlocks FixedWidth
build_prerequisites prime-thinning SparseSeries LabelGrowth
build_prerequisites empty-intervals PrimeCeiling SeparatedScales RationalScales PairedGaps ErrorTransfer SmallWitness GapPersistence GapRecord LocalRecord JumpLaw
for name in PeriodicBits PrimeBitmap BitmapFold OrderedPrimeFold ReadPrime SmallCombination ShortFraction PriceRange OddSaw SawEnergy ShiftedSaw ReciprocalSaw BackwardSaw HalfDigits PulseGap OneQuotient ErrorRatio DigitRun PulseControl RunControl ReverseRun InitialPulse TwoArguments ClosedChord ChordTotals EveryArc PairArc ExcessArc BlockProduct PackedQuotients EndSigns EndpointTest WordData TruePrefix PanelCost PackedRun PanelData ClosedPrice DoubleData ClosedDouble ClosedCounts SharpCounts ReturnCount RigidPacking ReturnProfile ReturnMax ReturnSigns BoxMaximum ExactZero PrimitiveReturn SharedReturn ArithmeticInput RecordPrice ReturnCriterion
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
for name in rep_step rep_bit stripe_bit cover_bit small_factor candidate_bit merge_eval Marks.low Marks.high marked_sieve first_prime NextPrime.pass NextPrime.take single_bit AtCut.join AtCut.evaluate read_prime coefficient_size additive_size combination Unity.best Unity.price price_mono Unity.covers Covers.refl Covers.trans saw_neg saw_zero saw_add saw_sub saw_positive saw_negative saw_size offset_window energy_range energy_stay jump_shift energy_jump pulse_add point_add turn_level turn_real turn_bound turn_alternatives turn_phase offset_change shifted_reciprocity pulse_bound pulse_trivial level_zero start_values residue_eval residue_zero turn_exact restore_eq low_interval restore_high restore_low two_energies increase_gap Unity.advance pull_error pull_back digit_covers Straddle.left Straddle.right Straddle.unit Straddle.scale abs_difference reciprocal_angle Unity.scale_bound Run.covers Run.regular Run.back angle_slack Fits.next Fits.terminal one_control Run.control lift_pair Run.reverse start_regular start_angle start_pulse Run.pulse_limit Run.two_arguments whole_chord missed_chord interior_chord hit_chord tally_sum tally_trivial smooth_lower smooth_upper smooth_total smooth_error pulse_accurate Run.accurate Accurate.translated phase_left phase_pulse pulse_shift chosen_arc Run.large_arc Run.excess Excess.fails act_initial act_assoc singleton_sound Panel.sound.combine decode_sound packed_range original_box Box.straddle Box.upper range_from_endpoint Data.data_match word_result real_prefix charge_one decode_growth costs_sound packed_run Panels.early Panels.late Panels.full Panels.all prime_box signed_finish closed_price sharp_bits coefficient_fails Doubled.early Doubled.late Doubled.full Doubled.all doubled_box signed_double closed_double double_bits double_fails count_standard count_pinned pinned_rotation lower_standard lower_pinned Separated.not_fraction denominator_standard denominator_pinned separated_zero NoReturn.count packed_equality Isolated.gaps Isolated.profile Isolated.maximum no_integer_between maximum_from_signs Box.maximum narrower twice_box exact_counts precise_box standard_maximum pinned_maximum primitive_isolated early_copy upper_profile ReturnCheck.which ReturnCheck.bounds ReturnCheck.profiles Checked.bounds long_box standard_bounds pinned_bounds peak_counts price_room priced_distance gap_from_price gap_closed gap_large reached gap_closed_max gap_large_max zero_iff pinned_return_iff SharpZero.saving zero_closed standard_closed
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Principal251.$name' depends on axioms:"
done
printf '\nVerified all 54 Lean modules.\n'
