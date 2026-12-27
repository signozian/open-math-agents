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
for name in BinaryNeighbors OrbitCrossing PositiveOrbit WordPhase LocalWidth WindowAnnulus ShortReturnTest SignedDefect ExactModulus UnequalWords LateInterval NarrowOrbit SteeredInterval PrimeIntervalTest ObservedWords PrimeTrees PrimeTrail WordSpans ProofTreeA ProofTreeB ProofTreeC ProofTreeD ProofTreeE ProofTreeF RunInnerLeft ExtraPrimes ExtendedTreeA ExtendedTreeB ExtendedTreeC ExtendedTreeD ExtendedTreeE ExtendedTreeF ExtendedTreeG ExtendedTreeH ExtendedTreeI RunExtendA RunExtendB RunExtendC RunExtendD RunExtendE RunExtendF RunExtendG RunExtendH LongRun RankBracket RunInnerRight RunOuterLeft RunOuterRight WitnessArithmetic LocalRanks CertifiedHit EndpointCeiling UpperMultiple ClosedBound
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
for name in distinct bin_gap close_pair crosses translate linear irrational_visits grid_lower misses orbit_iff word_pre word_tail orbit_tail word_diff width_lower width_upper local_tail difference_bound window_error detect certify reduce finite_iff late_hit_bound short_test defect_identity append_defect match_diff match_denominator same_den exact_mod full_mod angular_identity realized_residue exact_residue triple_match index_pos size_interval amplify narrow_visits bring_inside narrow_word from_word upper_order interval_iff three_primes_iff read_sample prefix_sample table_residue table_distance Lucas.binary_cast Lucas.certified no_prime next_prime prepend Trail.occurs word_split Trail.span Span.join Lucas.prime2027 Lucas.prime36523 Lucas.prime1689497 Lucas.prime2038745113 Lucas.prime1000000029292288229 Lucas.prime1000000045724503249 InnerLeft.run0 Lucas.prime920000000000000119 Lucas.prime37663 Lucas.prime218839 Lucas.prime2052343 Lucas.prime44515007 Lucas.prime7309460849 Lucas.prime38017032743777 Lucas.prime1000000029292311227 Lucas.prime1000000029292349201 Lucas.prime1000000029292378643 ExtendA.run0 ExtendB.run0 ExtendC.run0 ExtendD.run0 ExtendE.run0 ExtendF.run0 ExtendG.run0 ExtendH.run0 LongRun.union8 count_ceiling InBand.rank InnerRight.run0 OuterLeft.run0 OuterRight.run0 outer104 outer105 inner113 inner216 inner220 inner224 pair_bounds InBand.width_cases InBand.power_cases safe_to_within short_occurrence outer_occurrence root_lower label_ceiling word_ceiling endpoint_ceiling UpperMultiple.detect UpperMultiple.exclude long_occurrence denominator_split conventional_denominator pinned_denominator
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Collision251.$name' depends on axioms:"
done
printf '\nVerified all 54 Lean modules.\n'
