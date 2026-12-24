#!/usr/bin/env python3
"""
Cinna-style README & Campaign Verification Compliance Checker.

Verifies that:
1. Every campaign listed in the root README.md Results table exists under
   campaigns/<slug>/ and has all required governance artifacts (SPEC.md,
   oracle.py, verify.py, verification.json, PROOF.md, PRIOR_AUDIT.md,
   MORNING_REPORT.md).
2. verification.json reports overall_status == "PASS", exact_rational_verified == True,
   and matching SHA-256 hashes for anchored SPEC.md and oracle.py.
3. README.md verification badge matches verification.json, Lean 4 audit artifacts
   (if claiming ✅/🟢), and ROOT_REVIEW.md audit status:
     - ✅ : Full Lean 4 formalization (verified receipt + zero sorry/native_decide +
            standard axioms only) + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🟢 : Partial Lean 4 (verified receipt + zero sorry/native_decide + standard
            axioms only) + computer-assisted + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🟡 : Exact-rational / certified LP computer-assisted proof + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🧪 : Exact-rational verified on research + PENDING_EXTERNAL_AUDIT
     - ⬜ : Audited written proof / in-progress entry.
   (Optional ★ suffix denotes outside human confirmation.)
4. Every campaign directory under campaigns/ is tracked in README.md (no orphan results).
5. Whenever lean/lean_verification.json exists (or when badge is ✅/🟢), validates
   zero sorry/admit/native_decide/custom axioms, standard axioms only, and exact
   SHA-256 match for all Lean sources and toolchain manifests. Pass --run-lean to
   re-execute scripts/verify_lean.sh live.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README_PATH = ROOT / "README.md"
ROOT_REVIEW_PATH = ROOT / "ROOT_REVIEW.md"
CAMPAIGNS_DIR = ROOT / "campaigns"
LEAN_DIR = ROOT / "lean"
LEAN_RECEIPT_PATH = LEAN_DIR / "lean_verification.json"
VERIFY_LEAN_SCRIPT = ROOT / "scripts" / "verify_lean.sh"

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REQUIRED_FILES = [
    "SPEC.md",
    "oracle.py",
    "verify.py",
    "verification.json",
    "PROOF.md",
    "PRIOR_AUDIT.md",
    "MORNING_REPORT.md",
]

FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "custom axiom declaration"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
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


def verify_lean_artifacts(required: bool, run_live: bool = False) -> list[str]:
    """Validate Lean 4 sources, scripts/verify_lean.sh, ProofAudit.lean, and lean_verification.json."""
    errs: list[str] = []
    if not LEAN_DIR.is_dir():
        if required:
            errs.append("Lean 4 directory lean/ is missing (required for ✅/🟢 badge)")
        return errs

    if run_live:
        if not VERIFY_LEAN_SCRIPT.is_file():
            errs.append("Missing scripts/verify_lean.sh for --run-lean")
            return errs
        res = subprocess.run(["bash", str(VERIFY_LEAN_SCRIPT)], cwd=str(ROOT))
        if res.returncode != 0:
            errs.append("scripts/verify_lean.sh failed during --run-lean")
            return errs

    if not VERIFY_LEAN_SCRIPT.is_file():
        errs.append("Missing scripts/verify_lean.sh")
    if not (LEAN_DIR / "ProofAudit.lean").is_file():
        errs.append("Missing lean/ProofAudit.lean")

    lean_files = sorted(
        p for p in LEAN_DIR.rglob("*.lean") if ".lake" not in p.parts
    )
    if not lean_files:
        if required:
            errs.append("No .lean source files found under lean/")
        return errs

    for path in lean_files:
        code = strip_lean_comments(path.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_LEAN_PATTERNS:
            for m in re.finditer(pat, code):
                line_no = code[: m.start()].count("\n") + 1
                errs.append(f"lean/{path.relative_to(LEAN_DIR)}:{line_no}: forbidden '{label}'")

    if not LEAN_RECEIPT_PATH.is_file():
        if required:
            errs.append(
                "Missing lean/lean_verification.json receipt (run 'make lean' or "
                "'bash scripts/verify_lean.sh' before claiming ✅/🟢)"
            )
        return errs

    try:
        rdata = json.loads(LEAN_RECEIPT_PATH.read_text(encoding="utf-8"))
    except Exception as exc:
        errs.append(f"Invalid lean/lean_verification.json: {exc}")
        return errs

    if rdata.get("overall_status") != "PASS":
        errs.append(f"lean/lean_verification.json overall_status={rdata.get('overall_status')!r} != 'PASS'")

    audited = rdata.get("audited_theorems", {})
    if not isinstance(audited, dict) or not audited:
        errs.append("lean/lean_verification.json has no audited_theorems")
    else:
        for thm, axs in audited.items():
            disallowed = set(axs) - ALLOWED_LEAN_AXIOMS
            if disallowed:
                errs.append(f"Lean theorem {thm} uses disallowed axioms: {sorted(disallowed)}")

    recorded_hashes = rdata.get("source_hashes", {})
    expected_files = sorted(
        [
            LEAN_DIR / "lean-toolchain",
            LEAN_DIR / "lakefile.toml",
            LEAN_DIR / "lake-manifest.json",
        ]
        + lean_files,
        key=lambda p: p.relative_to(LEAN_DIR).as_posix(),
    )
    expected_rel = {p.relative_to(LEAN_DIR).as_posix() for p in expected_files if p.is_file()}
    if set(recorded_hashes.keys()) != expected_rel:
        errs.append(
            "lean/lean_verification.json source_hashes file set does not match lean/ "
            "(re-run 'make lean')"
        )
    else:
        for rel, rec_hash in recorded_hashes.items():
            actual_hash = sha256_file(LEAN_DIR / rel)
            if actual_hash != rec_hash:
                errs.append(
                    f"lean/{rel}: SHA-256 mismatch vs lean_verification.json "
                    "(re-run 'make lean')"
                )

    return errs


def parse_root_review_status() -> str:
    if not ROOT_REVIEW_PATH.exists():
        raise RuntimeError("Missing ROOT_REVIEW.md")
    text = ROOT_REVIEW_PATH.read_text(encoding="utf-8")
    m = re.search(r"\*\*Audit Status:\*\*\s*`([A-Z_]+)`", text)
    if not m:
        raise RuntimeError("Could not parse **Audit Status:** `<STATUS>` in ROOT_REVIEW.md")
    return m.group(1)


def parse_readme_results_table() -> list[dict[str, str]]:
    """Parse the Results (or legacy Campaigns) Markdown table from README.md."""
    if not README_PATH.exists():
        raise RuntimeError("Missing README.md")
    lines = README_PATH.read_text(encoding="utf-8").splitlines()
    rows: list[dict[str, str]] = []
    in_table = False
    headers: list[str] = []
    for line in lines:
        stripped = line.strip()
        if not in_table and stripped.startswith("|") and (
            ("Verification" in stripped and ("Problem" in stripped or "#" in stripped))
            or ("Campaign" in stripped and "Slug" in stripped)
        ):
            headers = [c.strip() for c in stripped.strip("|").split("|")]
            in_table = True
            continue
        if in_table:
            if not stripped.startswith("|"):
                break
            cells = [c.strip() for c in stripped.strip("|").split("|")]
            if all(set(c) <= {"-", ":", " "} for c in cells):
                continue
            if len(cells) != len(headers):
                raise RuntimeError(f"Malformed README table row: {line}")
            rows.append(dict(zip(headers, cells)))
    if not rows:
        raise RuntimeError("No Results table found in README.md")
    return rows


def extract_slug_and_id(row: dict[str, str]) -> tuple[str, str]:
    """Extract (label, campaign_slug) from either Results or legacy Campaigns row."""
    if "Slug" in row:
        m = re.search(r"`([a-z0-9_]+)`", row["Slug"])
        slug = m.group(1) if m else row["Slug"].strip()
        return row.get("Campaign", slug), slug

    joined = " ".join(row.values())
    m = re.search(r"campaigns/([a-z0-9_]+)/", joined)
    if not m:
        raise RuntimeError(f"Could not find campaigns/<slug>/ link in README row: {row}")
    slug = m.group(1)
    rank = row.get("#", "").strip()
    label = f"#{rank} {slug}" if rank else slug
    return label, slug


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify README.md badges and campaign receipts.")
    parser.add_argument(
        "--run-lean",
        action="store_true",
        help="Re-run scripts/verify_lean.sh live before validating the Lean receipt.",
    )
    args = parser.parse_args()

    errors: list[str] = []
    try:
        audit_status = parse_root_review_status()
        rows = parse_readme_results_table()
    except Exception as exc:
        print(f"[FAIL] Governance parse error: {exc}", file=sys.stderr)
        return 1

    any_lean_badge = False
    listed_slugs: set[str] = set()
    for row in rows:
        try:
            label, slug = extract_slug_and_id(row)
        except Exception as exc:
            errors.append(str(exc))
            continue

        raw_badge = (row.get("Verification") or row.get("Verified") or "").strip()
        badge = raw_badge.replace("★", "").strip()
        listed_slugs.add(slug)

        cdir = CAMPAIGNS_DIR / slug
        if not cdir.is_dir():
            errors.append(f"{label}: directory {cdir} does not exist")
            continue

        if badge == "⬜":
            continue

        for fname in REQUIRED_FILES:
            fpath = cdir / fname
            if not fpath.is_file():
                errors.append(f"{label}: missing required file {fname}")

        vpath = cdir / "verification.json"
        if not vpath.is_file():
            continue

        try:
            vdata = json.loads(vpath.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{label}: invalid verification.json: {exc}")
            continue

        overall = vdata.get("overall_status")
        exact_ok = vdata.get("exact_rational_verified")
        if overall != "PASS":
            errors.append(f"{label}: verification.json overall_status={overall!r} != 'PASS'")
        if exact_ok is not True:
            errors.append(f"{label}: verification.json exact_rational_verified={exact_ok!r} != True")

        # Verify anchored file hashes
        hashes = vdata.get("immutable_hashes", {})
        for anchor in ("SPEC.md", "oracle.py"):
            apath = cdir / anchor
            if apath.is_file():
                actual = sha256_file(apath)
                recorded = hashes.get(anchor)
                if recorded != actual:
                    errors.append(
                        f"{label}: SHA-256 mismatch for {anchor}: "
                        f"recorded={recorded}, actual={actual}"
                    )

        # Verify badge consistency with ROOT_REVIEW.md and Lean presence
        if badge in ("✅", "🟢"):
            any_lean_badge = True
            if audit_status != "APPROVED_FOR_MAIN":
                errors.append(
                    f"{label}: README badge is {badge} but ROOT_REVIEW.md status is {audit_status!r} "
                    "(must be APPROVED_FOR_MAIN)"
                )
        elif badge == "🟡":
            if audit_status != "APPROVED_FOR_MAIN":
                errors.append(
                    f"{label}: README badge is 🟡 but ROOT_REVIEW.md status is {audit_status!r} "
                    "(must be APPROVED_FOR_MAIN)"
                )
        elif badge == "🧪":
            if audit_status != "PENDING_EXTERNAL_AUDIT":
                errors.append(
                    f"{label}: README badge is 🧪 but ROOT_REVIEW.md status is {audit_status!r} "
                    "(expected PENDING_EXTERNAL_AUDIT)"
                )
        else:
            errors.append(
                f"{label}: unrecognized Verification badge {raw_badge!r} "
                "(use ✅, 🟢, 🟡, 🧪, or ⬜, optionally with ★)"
            )

    # Validate Lean 4 formalization whenever claimed (✅/🟢) or when receipt is present
    if any_lean_badge or LEAN_RECEIPT_PATH.is_file() or args.run_lean:
        errors.extend(verify_lean_artifacts(required=any_lean_badge, run_live=args.run_lean))

    # Check for orphan campaign directories not listed in README.md
    if CAMPAIGNS_DIR.is_dir():
        for child in sorted(CAMPAIGNS_DIR.iterdir()):
            if child.is_dir() and not child.name.startswith("."):
                if child.name not in listed_slugs:
                    errors.append(f"Orphan campaign directory campaigns/{child.name} not listed in README.md")

    if errors:
        print("[FAIL] README/verification compliance check failed:")
        for e in errors:
            print(f"  - {e}")
        return 1

    lean_note = ""
    if LEAN_RECEIPT_PATH.is_file():
        rdata = json.loads(LEAN_RECEIPT_PATH.read_text(encoding="utf-8"))
        lean_note = f"; Lean 4 receipt PASS ({rdata.get('theorem_count', 0)} theorems)"
    print(
        f"[PASS] Verified {len(rows)} campaign(s) in README.md "
        f"(ROOT_REVIEW.md status: {audit_status}{lean_note})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
