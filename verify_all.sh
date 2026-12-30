#!/usr/bin/env bash
# verify_all.sh: one-command deterministic verification of the Python suites,
# YAML metadata, Lean 4 static hygiene, temporary-directory LaTeX build,
# and optional Lean 4.37.0 kernel build (`--lean`).
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean | --help]

Runs the verification pipeline:
  1. Three deterministic Python 3 standard-library suites (verify/*.py)
     executed under `python3 -B -W error` (no third-party packages required).
  2. YAML validation of CITATION.cff and lean/formalization.yaml (if ruby or
     PyYAML is installed).
  3. Static hygiene audit of lean/ (every .lean file starts with `module`; zero
     sorry, admit, native_decide, or custom axiom).
  4. Temporary-directory LaTeX compilation of paper/paper.tex with zero-warning
     verification (if tectonic or pdflatex is installed).
  5. Lean 4.37.0 kernel build (`lake build` and `lake env lean Audit.lean`) when
     `--lean` is passed, or automatically on default runs if `lake` is installed.

Options:
  --python-only   Run Python suites, YAML checks, Lean static hygiene, and
                  temp-dir LaTeX build (if installed); skip `lake` build.
  --lean          Run Lean static hygiene, `lake build`, and `lake env lean Audit.lean`.
  --help, -h      Show this help message.
EOF
}

RUN_PYTHON=1
RUN_LATEX=1
RUN_LEAN=auto

while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only)
      RUN_PYTHON=1
      RUN_LATEX=1
      RUN_LEAN=0
      ;;
    --lean)
      RUN_PYTHON=0
      RUN_LATEX=0
      RUN_LEAN=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
START_TS=$SECONDS
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
SKIPPED=0

SCRIPTS=(
  "verify/verify_identities_and_cumulants.py"
  "verify/verify_exponents_and_seam.py"
  "verify/verify_ultradense_theorem_u.py"
)

run_lean_static_hygiene() {
  "$PYTHON" -B - "$DIR/lean" <<'PY'
import re, sys
from pathlib import Path

lean_root = Path(sys.argv[1])
if not lean_root.is_dir():
    print("FAIL: missing lean/ directory", file=sys.stderr)
    sys.exit(1)

lean_files = sorted(
    p for p in lean_root.rglob("*.lean")
    if ".lake" not in p.parts and ".git" not in p.parts
)
if not lean_files:
    print("FAIL: no .lean files found under lean/", file=sys.stderr)
    sys.exit(1)

def strip_comments_and_strings(src: str) -> str:
    out, i, n = [], 0, len(src)
    depth, line_c, in_str = 0, False, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if line_c:
            if ch == "\n":
                line_c = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1; i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1; i += 2
            elif ch == "\n":
                out.append("\n"); i += 1
            else:
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_str = False; out.append('""'); i += 1
            elif ch == "\n":
                out.append("\n"); i += 1
            else:
                i += 1
        elif ch == "-" and nxt == "-":
            line_c = True; i += 2
        elif ch == "/" and nxt == "-":
            depth = 1; i += 2
        elif ch == '"':
            in_str = True; i += 1
        else:
            out.append(ch); i += 1
    return "".join(out)

bad = []
tok_re = re.compile(r"\b(?:sorry|admit|native_decide)\b")
ax_re = re.compile(r"^\s*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)")

for lf in lean_files:
    rel = lf.relative_to(lean_root)
    raw = lf.read_text(encoding="utf-8")
    first = next((ln.strip() for ln in raw.splitlines() if ln.strip()), "")
    if first != "module" and not first.startswith("module "):
        bad.append(f"{rel}: missing leading `module` header (got {first!r})")
    cleaned = strip_comments_and_strings(raw)
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        for m in tok_re.finditer(line):
            bad.append(f"{rel}:L{lineno}: forbidden token '{m.group(0)}'")
        m_ax = ax_re.match(line)
        if m_ax:
            bad.append(f"{rel}:L{lineno}: custom axiom '{m_ax.group(1)}'")

if bad:
    for item in bad:
        print(f"  FAIL: {item}", file=sys.stderr)
    sys.exit(1)

print(f"  PASS: Lean static hygiene ({len(lean_files)}/{len(lean_files)} `module` headers, 0 sorry/admit/native_decide/axiom)")
PY
}

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Deterministic Python suites (zero dependencies) and metadata checks"
  FAILED=0
  for s in "${SCRIPTS[@]}"; do
    bname="$(basename "$s" .py)"
    if "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err"; then
      echo "  PASS: $s"
    else
      echo "  FAIL: $s" >&2
      cat "$OUT/$bname.out" "$OUT/$bname.err" >&2
      FAILED=1
    fi
  done

  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON VERIFICATION FAILED" >&2
    exit 1
  fi

  YAML_FILES=("$DIR/CITATION.cff")
  [[ -f "$DIR/lean/formalization.yaml" ]] && YAML_FILES+=("$DIR/lean/formalization.yaml")

  if command -v ruby >/dev/null 2>&1; then
    for yf in "${YAML_FILES[@]}"; do
      ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$yf"
      echo "  PASS: $(basename "$yf") parsed (ruby YAML)"
    done
  elif "$PYTHON" -B -c 'import yaml' 2>/dev/null; then
    for yf in "${YAML_FILES[@]}"; do
      "$PYTHON" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$yf"
      echo "  PASS: $(basename "$yf") parsed (PyYAML)"
    done
  else
    echo "  SKIP: neither ruby nor PyYAML found for YAML validation"
    SKIPPED=1
  fi

  run_lean_static_hygiene
fi

if [[ "$RUN_LATEX" -eq 1 ]]; then
  mkdir -p "$OUT/tex"
  cp "$DIR/paper/paper.tex" "$OUT/tex/paper.tex"
  if command -v tectonic >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      tectonic -X compile paper.tex --keep-logs >"$OUT/tex.out" 2>"$OUT/tex.err"
      test -s paper.pdf
      if grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >/dev/null 2>&1; then
        echo "  FAIL: paper/paper.tex produced LaTeX warnings or bad boxes" >&2
        grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >&2
        exit 1
      fi
    )
    echo "  PASS: paper/paper.tex temp-dir build (tectonic, 0 warnings)"
  elif command -v pdflatex >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      test -s paper.pdf
    )
    echo "  PASS: paper/paper.tex temp-dir build (pdflatex)"
  else
    echo "  SKIP: neither tectonic nor pdflatex found; skipped temp-dir LaTeX build"
    SKIPPED=1
  fi
fi

if [[ "$RUN_LEAN" == "1" || ( "$RUN_LEAN" == "auto" && -d "$DIR/lean" ) ]]; then
  if [[ "$RUN_PYTHON" -eq 0 ]]; then
    echo "=== Lean 4.37.0 static hygiene and kernel verification"
    run_lean_static_hygiene
  fi
  if command -v lake >/dev/null 2>&1; then
    (
      cd "$DIR/lean"
      lake build
      lake env lean Audit.lean >"$OUT/audit.out" 2>"$OUT/audit.err"
      if grep -E "sorryAx|ofReduceBool|Lean\.trustCompiler" "$OUT/audit.out" "$OUT/audit.err" >/dev/null 2>&1; then
        echo "  FAIL: non-standard axiom detected in Audit.lean" >&2
        cat "$OUT/audit.out" "$OUT/audit.err" >&2
        exit 1
      fi
    )
    echo "  PASS: Lean 4.37.0 build and Audit.lean axiom check"
  elif [[ "$RUN_LEAN" == "1" ]]; then
    echo "  FAIL: lake not found (required for --lean)" >&2
    exit 1
  else
    echo "  SKIP: lake not found; skipped Lean 4.37.0 build (pass --lean after installing elan)"
    SKIPPED=1
  fi
fi

ELAPSED=$((SECONDS - START_TS))
echo
echo "Result"
if [[ "$SKIPPED" -eq 0 ]]; then
  echo "  PASS (${ELAPSED}s)"
  echo "EVERYTHING PASSED."
else
  echo "  PARTIAL (core checks passed; optional tool skipped, ${ELAPSED}s)"
fi
