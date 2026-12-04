#!/usr/bin/env bash
# Check that the theorems proved in ../ObddLB have exactly the statements of Challenge.lean.
#
#   bash check.sh            # from this directory, after `lake exe cache get` and `bash tools.sh`
#   NANODA=1 bash check.sh   # also check the proofs with the nanoda kernel (after NANODA=1 bash tools.sh)
#
# It runs Comparator (https://github.com/leanprover/comparator) on comparator.json. Comparator
# builds Challenge and Solution, exports the four theorems and everything they depend on from
# each, and checks: (1) each theorem has the same statement in both, and every constant that
# the statements depend on, directly or through other constants, is identical in both; (2) the
# proofs use no axiom other than propext, Quot.sound and Classical.choice; (3) the Lean kernel
# accepts the exported proofs (and, with NANODA=1, so does nanoda). Success ends with the line
# "Your solution is okay!" and exit code 0.
#
# The tools are taken from ./.tools/bin (built by tools.sh), or from the paths in COMPARATOR,
# COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA. As Comparator's README
# asks, the run is confined by systemd-run: no AF_UNIX sockets; and at most MEM (default 10G)
# of memory with no swap, so that a run that needs more is killed alone. Measured: the
# largest process used 6.6 GB.
#
# Before Comparator starts, this script builds Solution, and with it the library ../ObddLB, with
# an ordinary `lake build Solution` (same memory cap). Comparator builds inside a sandbox that
# may not write to ../ObddLB/.lake, so on a fresh checkout, where the library has never been
# built, its own build of Solution fails with "permission denied".
# After the build here, Comparator's build finds everything up to date. The first run therefore
# takes a few minutes longer. This step proves nothing by itself: the comparison, the axiom
# check and the kernel replay are all Comparator's, on the files this build produced.
set -euo pipefail
cd "$(dirname "$0")"
t="$PWD/.tools/bin"
cmp="${COMPARATOR:-$t/comparator}"
export COMPARATOR_LANDRUN="${COMPARATOR_LANDRUN:-$t/landrun}"
export COMPARATOR_LEAN4EXPORT="${COMPARATOR_LEAN4EXPORT:-$t/lean4export}"
cfg=comparator.json
env=(-E PATH="$PATH" -E HOME="$HOME" -E COMPARATOR_LANDRUN="$COMPARATOR_LANDRUN"
     -E COMPARATOR_LEAN4EXPORT="$COMPARATOR_LEAN4EXPORT")
if [ "${NANODA:-0}" = 1 ]; then
  cfg=comparator-nanoda.json
  env+=(-E COMPARATOR_NANODA="${COMPARATOR_NANODA:-$t/nanoda_bin}")
fi
for f in "$cmp" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT"; do
  [ -x "$f" ] || { echo "check.sh: $f not found; run tools.sh first (see README.md)" >&2; exit 2; }
done
echo "check.sh: building Solution and the library ../ObddLB (outside the sandbox)" >&2
systemd-run --user --wait --pipe --quiet -p MemoryMax="${MEM:-10G}" -p MemorySwapMax=0 \
  -E PATH="$PATH" -E HOME="$HOME" --working-directory "$PWD" -- lake build Solution
exec systemd-run --user --wait --pipe --quiet \
  --property=RestrictAddressFamilies=~AF_UNIX -p MemoryMax="${MEM:-10G}" -p MemorySwapMax=0 \
  "${env[@]}" --working-directory "$PWD" -- lake env "$cmp" "$cfg"
