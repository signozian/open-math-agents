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
prior=$(CDPATH= cd -- "$src/../../window-sieve/lean" && pwd)
mkdir "$objects/OMAReductions"
for name in OMAReductions/R_Erdos251_erdos_251_R3 OneWindow Remote Hybrid WordCore Packets Response Boundary Signal Predictor Alignment
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$objects/$name.olean" "$prior/$name.lean" >"$objects/prerequisite.log" 2>&1 || {
         cat "$objects/prerequisite.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/prerequisite.log"; then exit 1; fi
done
prerequisite=$(CDPATH= cd -- "$src/../../one-gap/lean" && pwd)
for name in Intensity BandLength Advantage
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prerequisite" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$prerequisite/$name.lean" >"$objects/pre.log" 2>&1 || {
         cat "$objects/pre.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/pre.log"; then exit 1; fi
done
prerequisite=$(CDPATH= cd -- "$src/../../divisor-spectrum/lean" && pwd)
for name in SquareMass Ramanujan SquareTest ClockPulse Progressions PowerLevel Density LogLevel Subpower Online
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prerequisite" -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -o "$objects/$name.olean" "$prerequisite/$name.lean" >"$objects/pre.log" 2>&1 || {
         cat "$objects/pre.log"
         exit 1
    }
    if grep -F 'sorryAx' "$objects/pre.log"; then exit 1; fi
done
for name in Duration Tally Band Sampling BiasEstimate Rough OneBit Tent Aggregates Margins TwoBits Periodic ArcBound Prefix ArcTotal ArcEstimate Leading Tuning EarlierPositions TopBits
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
grep -Fq "'Boolean251.duration_eq' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Duration.log"
grep -Fq "'Boolean251.flags_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Tally.log"
grep -Fq "'Boolean251.target_supply' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Band.log"
grep -Fq "'Boolean251.proper' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Rough.log"
grep -Fq "'Boolean251.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/OneBit.log"
grep -Fq "'Boolean251.fixed_cut_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/OneBit.log"
grep -Fq "'Boolean251.preset_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/OneBit.log"
grep -Fq "'Boolean251.single_margin' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Margins.log"
grep -Fq "'Boolean251.double_margin' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Margins.log"
grep -Fq "'Boolean251.two_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/TwoBits.log"
grep -Fq "'Boolean251.fixed_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/TwoBits.log"
grep -Fq "'Boolean251.Profile.arc' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/ArcBound.log"
grep -Fq "'Boolean251.Profile.advantage' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/ArcEstimate.log"
grep -Fq "'Boolean251.top_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Leading.log"
grep -Fq "'Boolean251.leading_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Tuning.log"
grep -Fq "'Boolean251.digit_check' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/EarlierPositions.log"
grep -Fq "'Boolean251.direct_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/TopBits.log"
printf '%s\n' 'Verified all twenty modules. The frequency comparison on arbitrarily late bands remains open.'
