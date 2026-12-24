#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="${ROOT_DIR}/lean"

if [ -d "${HOME}/.elan/bin" ]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "[FAIL] 'lake' not found in PATH (install elan from https://elan.lean-lang.org)." >&2
  exit 1
fi

echo "==> [1/3] Static source audit (zero sorry / admit / native_decide / custom axioms)..."
python3 - "${LEAN_DIR}" <<'PY'
import re
import sys
from pathlib import Path

lean_dir = Path(sys.argv[1])
lean_files = sorted(
    p for p in lean_dir.rglob("*.lean")
    if ".lake" not in p.parts
)
if not lean_files:
    print("[FAIL] No .lean source files found under lean/", file=sys.stderr)
    sys.exit(1)

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "custom axiom declaration"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
]

errors = []
for path in lean_files:
    code = strip_lean_comments(path.read_text(encoding="utf-8"))
    for pat, label in FORBIDDEN:
        for m in re.finditer(pat, code):
            line_no = code[:m.start()].count("\n") + 1
            errors.append(f"{path.relative_to(lean_dir)}:{line_no}: forbidden '{label}'")

if errors:
    print("[FAIL] Static Lean source audit failed:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"[PASS] Static audit clean across {len(lean_files)} Lean file(s).")
PY

echo "==> [2/3] Building Lean 4 targets (EconConjectures, ProofAudit)..."
(cd "${LEAN_DIR}" && lake build EconConjectures ProofAudit)

echo "==> [3/3] Auditing kernel axioms via lean/ProofAudit.lean..."
AUDIT_OUT="$(cd "${LEAN_DIR}" && lake env lean ProofAudit.lean 2>&1)"
echo "${AUDIT_OUT}"

python3 - "${LEAN_DIR}" "${AUDIT_OUT}" <<'PY'
import hashlib
import json
import re
import sys
from pathlib import Path

lean_dir = Path(sys.argv[1])
audit_out = sys.argv[2]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "EconConjectures.DiD.IsBJS.variance_le",
    "EconConjectures.DiD.IsBJS.unique",
    "EconConjectures.DiD.admissible_csnt",
    "EconConjectures.DiD.admissible_minimaxBias",
    "EconConjectures.DiD.lemma1_cohort_weak_duality",
    "EconConjectures.DiD.lemma1_weak_duality",
    "EconConjectures.DiD.proposition1_curvature_floor",
    "EconConjectures.DiD.proposition1_minimaxBias_attains",
    "EconConjectures.DiD.proposition1_zero_eps_collapse",
    "EconConjectures.DiD.theorem1_nonpos_preweight_dominance",
    "EconConjectures.DiD.theorem1_c1_bjs_strict",
    "EconConjectures.DiD.worstCaseBias_eq_canonical_quadratic",
    "EconConjectures.DiD.witness3_csnt_bias",
    "EconConjectures.DiD.witness3_csnyt_bias",
    "EconConjectures.DiD.witness3_csnyt_lt_csnt",
    "EconConjectures.DiD.witness1_isBJS",
    "EconConjectures.DiD.witness1A_csnt_bias",
    "EconConjectures.DiD.witness1A_bjs_bias",
    "EconConjectures.DiD.witness1A_bjs_lt_csnt",
    "EconConjectures.DiD.witness1B_csnt_bias",
    "EconConjectures.DiD.witness1B_bjs_bias",
    "EconConjectures.DiD.witness1B_bjs_lt_csnt",
]

found = {}
for line in audit_out.splitlines():
    m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", line.strip())
    if m_dep:
        thm = m_dep.group(1)
        axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        found[thm] = axioms
        continue
    m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", line.strip())
    if m_none:
        found[m_none.group(1)] = set()

errors = []
for thm in EXPECTED_THEOREMS:
    if thm not in found:
        errors.append(f"Missing theorem from ProofAudit output: {thm}")
        continue
    disallowed = found[thm] - ALLOWED_AXIOMS
    if disallowed:
        errors.append(f"{thm} depends on disallowed axioms: {sorted(disallowed)}")

for thm, axs in found.items():
    disallowed = axs - ALLOWED_AXIOMS
    if disallowed:
        errors.append(f"{thm} depends on disallowed axioms: {sorted(disallowed)}")

if errors:
    print("[FAIL] Lean axiom audit failed:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

tracked_files = sorted(
    [
        lean_dir / "lean-toolchain",
        lean_dir / "lakefile.toml",
        lean_dir / "lake-manifest.json",
    ] + [p for p in lean_dir.rglob("*.lean") if ".lake" not in p.parts],
    key=lambda p: p.relative_to(lean_dir).as_posix(),
)

receipt = {
    "campaign": "econ_004_did_minimax",
    "overall_status": "PASS",
    "lean_toolchain": (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip(),
    "allowed_axioms": sorted(ALLOWED_AXIOMS),
    "theorem_count": len(EXPECTED_THEOREMS),
    "audited_theorems": {
        thm: sorted(found[thm]) for thm in EXPECTED_THEOREMS
    },
    "source_hashes": {
        p.relative_to(lean_dir).as_posix(): sha256_file(p)
        for p in tracked_files
        if p.is_file()
    },
}

receipt_path = lean_dir / "lean_verification.json"
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

all_used = sorted(set().union(*found.values())) if found else []
print(
    f"[PASS] Lean 4 kernel audit verified {len(EXPECTED_THEOREMS)} theorems; "
    f"axioms used: {all_used} (subset of {sorted(ALLOWED_AXIOMS)})."
)
print(f"[PASS] Wrote deterministic receipt: {receipt_path}")
PY
