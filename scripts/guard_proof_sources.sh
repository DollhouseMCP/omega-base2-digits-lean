#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|unsafe)([^[:alnum:]_]|$)|set_option (autoImplicit true|warningAsError false)' \
    OmegaBase2 OmegaBase2.lean Axioms.lean Controls.lean; then
  exit 1
fi
if grep -rnE 'NumericData|AboveThresholds|successiveThresholds' OmegaBase2 OmegaBase2.lean; then
  echo "Unexpected product separation in the ratio proof." >&2
  exit 1
fi
test -z "$(git ls-files -- vendor/ .lake/)"
if git grep --cached -nE '/(Users|Volumes)/'; then
  echo "Remove machine-local paths." >&2
  exit 1
fi
bash scripts/fetch_deps.sh
