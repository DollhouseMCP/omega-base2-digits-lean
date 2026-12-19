#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

bash scripts/fetch_chudnovsky.sh "$@"
rev=812931454528363fd8485e6e27dd76af69b1d962
dest=vendor/lemniscate
manifest="$PWD/scripts/lemniscate.sha256"

verify() {
  (cd "$1" && shasum -a 256 -c "$manifest" >/dev/null)
  echo "Verified $(wc -l < "$manifest" | tr -d ' ') lemniscate files at $rev"
}

if [[ ! -e "$dest" ]]; then
  temp=$(mktemp -d vendor/.lemniscate.XXXXXXXX)
  trap 'rm -rf "$temp"' EXIT
  git init -q "$temp"
  git -C "$temp" fetch -q --depth 1 \
    https://github.com/DollhouseMCP/lemniscate-partly-smooth.git "$rev"
  test "$(git -C "$temp" rev-parse FETCH_HEAD)" = "$rev"
  git -C "$temp" checkout -q --detach FETCH_HEAD
  verify "$temp"
  mkdir -p "$temp/vendor"
  ln -s ../../chudnovsky "$temp/vendor/chudnovsky"
  mv "$temp" "$dest"
else
  verify "$dest"
fi
test "$(readlink "$dest/vendor/chudnovsky")" = ../../chudnovsky
test "$dest/vendor/chudnovsky" -ef vendor/chudnovsky
