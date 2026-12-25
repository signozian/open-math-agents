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
prior=$(CDPATH= cd -- "$src/../../marked-moments/lean" && pwd)
for name in Arc PoissonBound Quadrature Grid
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/$name.olean" "$prior/$name.lean"
done
prior=$(CDPATH= cd -- "$src/../../window-sieve/lean" && pwd)
for name in Remote Hybrid WordCore Packets
do
    printf 'Building prerequisite %s\n' "$name"
    lean --root="$prior" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$objects/$name.olean" "$prior/$name.lean"
done
for name in LawExtension Upward Reprice CappedLaw GridMinimum CommonMinimum GridPrice FiniteDual PriceDual JointTable LiftHeights LocalBarrier LocalPacket BernoulliSquare SquareTruncation Aggregate251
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
for name in bounded_law local_barrier packet_exclusion partial_square aggregate_pinned
do
    grep -h 'depends on axioms' "$objects"/*.log | grep -Fq "'Joint251.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
printf '\nVerified all sixteen Lean modules.\n'
