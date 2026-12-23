#!/bin/bash
# Differential test of spectec-lean (this Lake project) against the OCaml Lean backend (`spectec --lean`).
#
#   ./test.sh            # wasm-1.0, wasm-2.0, wasm-3.0 and doc/example/NanoWasm.spectec
#
# For each spec: `spectec SPECS --lean-il-json -o X.json`, then `spectec-lean X.json -o X.lean`; X.lean must be
# byte-identical to the output of `spectec SPECS --lean`, and the stderr of `--lean` (front-end and backend
# warnings) must be the stderr of the JSON run followed by the stderr of spectec-lean.
# With ROUNDTRIP=1 it also checks the JSON reader: `json-roundtrip X.json -o X.rt.json` re-encodes what
# spectec-lean decoded (Test/IlToJson.lean), and X.rt.json must equal X.json as a JSON value (needs python3).
#
# Environment:
#   SPECTEC       the OCaml spectec (default: ../../../_build/default/src/exe-spectec/main.exe; build it with
#                 `dune build src/exe-spectec/main.exe` in spectec/)
#   SPECTEC_LEAN  the Lean executable (default: .lake/build/bin/spectec-lean; built here with `lake build` if missing)
#   JSON_RT       the round-trip executable (default: .lake/build/bin/json-roundtrip; `lake build json-roundtrip`)
#   KEEP=1        keep the work directory
# Prints SKIP and exits 0 if spectec-lean is missing and `lake` is not on PATH.
# Not part of `dune runtest` (it needs a Lean toolchain). Exit code: 0 iff every check passed.
# Memory: wasm-3.0 needs about 2 GB in each executable.

set -u
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)                                    # spectec/
SPECTEC=${SPECTEC:-$ROOT/_build/default/src/exe-spectec/main.exe}
SPECTEC_LEAN=${SPECTEC_LEAN:-$HERE/.lake/build/bin/spectec-lean}
JSON_RT=${JSON_RT:-$HERE/.lake/build/bin/json-roundtrip}

if [ ! -x "$SPECTEC" ]; then
  echo "test.sh: no OCaml spectec at $SPECTEC (build it, or set SPECTEC)" >&2; exit 2
fi
if [ ! -x "$SPECTEC_LEAN" ]; then
  if ! command -v lake > /dev/null; then echo "SKIP: no $SPECTEC_LEAN and no lake on PATH"; exit 0; fi
  (cd "$HERE" && lake build) || exit 2
fi
if [ -n "${ROUNDTRIP:-}" ] && [ ! -x "$JSON_RT" ]; then
  if ! command -v lake > /dev/null; then echo "SKIP: no $JSON_RT and no lake on PATH"; exit 0; fi
  (cd "$HERE" && lake build json-roundtrip) || exit 2
fi

W=$(mktemp -d "${TMPDIR:-/tmp}/spectec-lean-test.XXXXXX")
[ -n "${KEEP:-}" ] && echo "work directory: $W" || trap 'rm -rf "$W"' EXIT
fails=0

# check NAME CWD SPECS... : one spec through both paths (the spec paths are relative to CWD)
check() {
  local name=$1 cwd=$2; shift 2
  local o=$W/$name ok=1
  (cd "$cwd" && "$SPECTEC" "$@" --lean -o "$o.ocaml.lean") > "$o.ocaml.out" 2> "$o.ocaml.err"
  local orc=$?
  (cd "$cwd" && "$SPECTEC" "$@" --lean-il-json -o "$o.json") > "$o.json.out" 2> "$o.json.err"
  local jrc=$?
  if [ "$jrc" -ne 0 ]; then
    echo "FAIL $name: --lean-il-json exited with $jrc: $(head -n1 "$o.json.err")"; fails=$((fails+1)); return
  fi
  SPECTEC_ARGV0=$SPECTEC "$SPECTEC_LEAN" "$o.json" -o "$o.lean" > "$o.lean.out" 2> "$o.lean.err"
  local lrc=$?
  if [ "$orc" -ne "$lrc" ]; then echo "FAIL $name: exit code $orc (OCaml) vs $lrc (spectec-lean)"; ok=0
  elif [ "$orc" -eq 0 ] && ! cmp -s "$o.ocaml.lean" "$o.lean"; then
    echo "FAIL $name: the Lean files differ:"; diff "$o.ocaml.lean" "$o.lean" | head -20; ok=0
  fi
  if ! cat "$o.json.err" "$o.lean.err" | cmp -s - "$o.ocaml.err"; then
    echo "FAIL $name: stderr differs:"; cat "$o.json.err" "$o.lean.err" | diff "$o.ocaml.err" - | head -20; ok=0
  fi
  if [ -n "${ROUNDTRIP:-}" ]; then
    if ! "$JSON_RT" "$o.json" -o "$o.rt.json" 2> "$o.rt.err"; then
      echo "FAIL $name: json-roundtrip: $(head -n1 "$o.rt.err")"; ok=0
    elif ! python3 - "$o.json" "$o.rt.json" <<'EOF'
import json, sys
# equal as JSON values; canonical text, so that true/1 and 1/1.0 stay different
canon = lambda p: json.dumps(json.load(open(p, encoding="utf-8")), sort_keys=True, ensure_ascii=True, separators=(",", ":"))
sys.exit(canon(sys.argv[1]) != canon(sys.argv[2]))
EOF
    then echo "FAIL $name: the round trip of the IL JSON differs from it"; ok=0; fi
  fi
  if [ "$ok" -eq 1 ]; then echo "ok   $name"; else fails=$((fails+1)); fi
}

shopt -s nullglob
export LC_ALL=C
for v in 1.0 2.0 3.0; do
  specs=("$ROOT/_specification/wasm-$v"/*.spectec)
  [ ${#specs[@]} -gt 0 ] || { echo "FAIL wasm-$v: no spec files"; fails=$((fails+1)); continue; }
  check "wasm-$v" "$ROOT/test-lean" "${specs[@]/#"$ROOT"/..}"     # ../_specification/..., as in test-lean/dune
done
check nanowasm "$ROOT/doc/example" NanoWasm.spectec

if [ "$fails" -eq 0 ]; then echo "all passed"; else echo "$fails failed"; fi
[ "$fails" -eq 0 ]
