#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CHARON="${CHARON:-charon}"

"$CHARON" rustc \
  --extract-opaque-bodies \
  --precise-drops \
  --collect-instantiated-layouts \
  --extract-foreign-types \
  --no-doc-comments \
  --no-code-duplication \
  --dest-file "$SCRIPT_DIR/generic_matrix.llbc" \
  -- -C panic=abort -C overflow-checks=off "$SCRIPT_DIR/generic_matrix.rs"
