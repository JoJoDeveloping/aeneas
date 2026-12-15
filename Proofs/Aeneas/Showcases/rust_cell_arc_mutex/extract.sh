#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CHARON="${CHARON:-/usr/local/google/home/jhostert/internship/aeneas/dev/charon/bin/charon}"

"$CHARON" rustc \
  --extract-opaque-bodies \
  --precise-drops \
  --collect-instantiated-layouts \
  --extract-foreign-types \
  --no-doc-comments \
  --no-code-duplication \
  --consts bytes \
  --dest-file "$SCRIPT_DIR/cell_arc_mutex.llbc" \
  -- -C panic=abort -C overflow-checks=off "$SCRIPT_DIR/cell_arc_mutex.rs"
