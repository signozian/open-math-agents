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
for name in SquareMass Ramanujan SquareTest ClockPulse Progressions PowerLevel Density LogLevel Subpower Online Centering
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
grep -Fq "'Spectrum251.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Ramanujan.log"
grep -Fq "'Spectrum251.count_exact' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/ClockPulse.log"
grep -Fq "'Spectrum251.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/PowerLevel.log"
grep -Fq "'Spectrum251.logarithmic_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/LogLevel.log"
grep -Fq "'Spectrum251.subpower_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Subpower.log"
grep -Fq "'Spectrum251.online_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Online.log"
grep -Fq "'Spectrum251.centered' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Centering.log"
grep -Fq "'Spectrum251.period' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/Centering.log"
printf '%s\n' 'Verified all eleven modules. Cancellation for the specific forecast is open.'
