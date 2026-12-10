#!/usr/bin/env bash
# Renders the social images from the HTML templates in site/cards/ with headless Chrome:
#   site/img/card.png              launch image and og:image (1600x900)
#   site/img/hero.png              the book as marks, with a legend, for the README (1600x900)
#   site/img/findings/<id>.png     one card per curated finding (1600x900)
# Run tools/site_data.py first. Needs Google Chrome and a network connection for the web fonts.
# Set CHROME to use another Chrome binary and CHROME_PROFILE_DIR to choose where the
# throwaway browser profile goes (default: a new temporary directory, deleted afterwards).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SITE="$ROOT/site"
CHROME="${CHROME:-/Applications/Google Chrome.app/Contents/MacOS/Google Chrome}"
if [[ -n "${CHROME_PROFILE_DIR:-}" ]]; then
  PROFILE="$CHROME_PROFILE_DIR/ztl-render-profile"
  mkdir -p "$PROFILE"
else
  PROFILE="$(mktemp -d)"
  trap 'rm -rf "$PROFILE"' EXIT
fi

[[ -x "$CHROME" ]] || { echo "Chrome not found at $CHROME; set CHROME to its binary." >&2; exit 1; }
[[ -f "$SITE/data/bundle.js" ]] || { echo "site/data/bundle.js is missing; run python3 tools/site_data.py first." >&2; exit 1; }

shoot() { # shoot <page relative to site/cards> <out png> <width> <height>
  "$CHROME" --headless=new --hide-scrollbars --force-device-scale-factor=1 --disable-gpu \
    --user-data-dir="$PROFILE" --no-first-run --no-default-browser-check \
    --virtual-time-budget=10000 --run-all-compositor-stages-before-draw \
    --window-size="$3,$4" --screenshot="$2" "file://$SITE/cards/$1" >/dev/null 2>&1
  [[ -s "$2" ]] || { echo "failed to render $1" >&2; exit 1; }
  echo "rendered ${2#"$ROOT"/}"
}

mkdir -p "$SITE/img/findings"
shoot card.html "$SITE/img/card.png" 1600 900
shoot hero.html "$SITE/img/hero.png" 1600 900
ids=$(python3 -c 'import json,sys; print("\n".join(f["id"] for f in json.load(open(sys.argv[1]))))' "$SITE/data/findings.json")
for id in $ids; do
  shoot "finding.html?id=$id" "$SITE/img/findings/$id.png" 1600 900
done
# Drop images of findings that are no longer in findings.json.
for f in "$SITE"/img/findings/*.png; do
  id="$(basename "$f" .png)"
  grep -qx -- "$id" <<<"$ids" || { rm -f "$f"; echo "removed stale ${f#"$ROOT"/}"; }
done

# Strip every ancillary PNG chunk except colour information, so the files carry no
# text, timestamps or other metadata.
python3 - "$SITE/img" <<'PY'
import pathlib, struct, sys
KEEP = {b"IHDR", b"PLTE", b"tRNS", b"IDAT", b"IEND", b"sRGB", b"gAMA", b"cHRM"}
for p in sorted(pathlib.Path(sys.argv[1]).rglob("*.png")):
    data = p.read_bytes()
    assert data[:8] == b"\x89PNG\r\n\x1a\n", p
    out, i, dropped = [data[:8]], 8, []
    while i < len(data):
        n, kind = struct.unpack(">I4s", data[i:i + 8])
        chunk = data[i:i + 12 + n]
        if kind in KEEP:
            out.append(chunk)
        else:
            dropped.append(kind.decode("latin-1"))
        i += 12 + n
    p.write_bytes(b"".join(out))
    if dropped:
        print(f"stripped {','.join(dropped)} from {p.name}")
PY
# Clear macOS extended attributes (quarantine, provenance) that the browser adds.
if command -v xattr >/dev/null 2>&1; then xattr -cr "$SITE/img"; fi
echo "done"
