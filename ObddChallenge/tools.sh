#!/usr/bin/env bash
# Build the checking tools into ./.tools (not tracked by git), at pinned commits:
#   comparator   leanprover/comparator   d03acab (tag v4.34.0), built with Lean v4.34.1
#   lean4export  leanprover/lean4export  076e8e5 (the revision in comparator's lake-manifest.json)
#   landrun      Zouuup/landrun          573aa72 (branch main on 2026-11-26)
#   nanoda_bin   ammkrn/nanoda_lib       0da9f98 (only with NANODA=1)
# Needs git, elan/lake, Go (for landrun) and, with NANODA=1, cargo. About 3 minutes.
#
#   bash tools.sh            # comparator, lean4export, landrun
#   NANODA=1 bash tools.sh   # also nanoda_bin
#
# Comparator has no tag for v4.34.1. Its v4.34.0 sources build unchanged with v4.34.1, which
# is what the Lean project is pinned to, and lean4export must be built with the same Lean as
# the project, so this script overrides Comparator's lean-toolchain file.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"; t="$here/.tools"; mkdir -p "$t/bin"
fetch() { # fetch URL DIR COMMIT
  [ -d "$2/.git" ] || git clone --quiet "$1" "$2"
  git -C "$2" fetch --quiet origin "$3" 2>/dev/null || true
  git -C "$2" checkout --quiet "$3"
}
fetch https://github.com/leanprover/comparator.git "$t/comparator" d03acab154d269c06e60e4de7e4cc85deebff94b
cp "$here/lean-toolchain" "$t/comparator/lean-toolchain"
grep -q '"rev": "076e8e57707e813375e8f9da8bf989799ace9680"' "$t/comparator/lake-manifest.json" \
  || { echo "tools.sh: comparator's manifest does not pin lean4export 076e8e5" >&2; exit 1; }
(cd "$t/comparator" && systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 \
  lake build lean4export comparator)
ln -sf "$t/comparator/.lake/build/bin/comparator" "$t/bin/comparator"
ln -sf "$t/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export" "$t/bin/lean4export"
fetch https://github.com/Zouuup/landrun.git "$t/landrun" 573aa723afb16bb1da2dbe24fc00df46cd0ad13b
(cd "$t/landrun" && GOPATH="$t/gopath" GOCACHE="$t/gocache" go build -o "$t/bin/landrun" ./cmd/landrun)
if [ "${NANODA:-0}" = 1 ]; then
  fetch https://github.com/ammkrn/nanoda_lib.git "$t/nanoda_lib" 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
  (cd "$t/nanoda_lib" && cargo build --release)
  ln -sf "$t/nanoda_lib/target/release/nanoda_bin" "$t/bin/nanoda_bin"
fi
ls -l "$t/bin"
