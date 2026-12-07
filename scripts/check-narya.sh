#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
archive=narya-900e3a0-20261203-linux-x86_64-static.tar.gz
member=narya-900e3a0-20261203/narya
url="https://github.com/synthetic-research/hott/releases/download/checkpoint-xv-import/$archive"
binary_hash=aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d
if [[ -z "${NARYA:-}" ]]; then
  curl -fsSL --retry 3 -o "$tmp/$archive" "$url"
  echo "1a0e91f88244fc3cfacd5a4a34aa5bf7ccf3254cb1f808192efd21f420d10479  $tmp/$archive" | sha256sum -c -
  tar -xzf "$tmp/$archive" -C "$tmp" "$member"
  NARYA="$tmp/$member"
fi
echo "$binary_hash  $NARYA" | sha256sum -c -
"$NARYA" -version
mapfile -d '' sources < <(find lib topics -type f -name '*.ny' -print0 | sort -z)
if [[ ${#sources[@]} -eq 0 ]]; then
  echo "No Narya sources found" >&2
  exit 1
fi
for source in "${sources[@]}"; do
  echo "Checking $source"
  if grep -nE '^[[:space:]]*axiom([[:space:]]|$)|[?]|¿|ʔ|⁇' "$source"; then
    echo "Forbidden axiom or hole syntax in $source" >&2
    exit 1
  fi
  "$NARYA" -no-reformat -source-only -no-write-compiled -v "$source" 2>&1 | tee "$tmp/check.log"
  if grep -E '\[(I0001|I3003|W3000|E3002)\]|containing [0-9]+ holes?' "$tmp/check.log"; then
    echo "Narya reported an axiom or hole in $source" >&2
    exit 1
  fi
done
