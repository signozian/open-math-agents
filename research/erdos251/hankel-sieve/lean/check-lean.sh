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
prior=$(CDPATH= cd -- "$src/../../divisor-weights/lean" && pwd)
for name in HalfPlane Columns
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/$name.olean" "$prior/$name.lean"
done
for name in HankelDisk HankelEnergy HankelRoots HankelBuild BandAccount HankelTransfer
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
if grep -h 'depends on axioms' "$objects"/*.log | grep -vF '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
grep -Fq "'Hankel251.unhit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/HankelTransfer.log"
grep -Fq "'Hankel251.zero_free' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/HankelRoots.log"
grep -Fq "'Hankel251.no_pole' depends on axioms: [propext, Classical.choice, Quot.sound]" "$objects/HankelBuild.log"
printf '\nVerified all six Lean modules.\n'
