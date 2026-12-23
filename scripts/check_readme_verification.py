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
3. README.md verification badge matches both verification.json, Lean artifacts
   (if claiming ✅/🟢), and ROOT_REVIEW.md audit status:
     - ✅ : Full Lean 4 formalization + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🟢 : Partial Lean 4 + computer-assisted + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🟡 : Exact-rational / certified LP computer-assisted proof + overall_status == "PASS" + APPROVED_FOR_MAIN
     - 🧪 : Exact-rational verified on research + PENDING_EXTERNAL_AUDIT
     - ⬜ : Audited written proof / in-progress entry.
   (Optional ★ suffix denotes outside human confirmation.)
4. Every campaign directory under campaigns/ is tracked in README.md (no orphan results).
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README_PATH = ROOT / "README.md"
ROOT_REVIEW_PATH = ROOT / "ROOT_REVIEW.md"
CAMPAIGNS_DIR = ROOT / "campaigns"

REQUIRED_FILES = [
    "SPEC.md",
    "oracle.py",
    "verify.py",
    "verification.json",
    "PROOF.md",
    "PRIOR_AUDIT.md",
    "MORNING_REPORT.md",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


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


def has_lean_files(cdir: Path) -> bool:
    return any(cdir.rglob("*.lean")) or (ROOT / "lean").is_dir() and any((ROOT / "lean").rglob("*.lean"))


def main() -> int:
    errors: list[str] = []
    try:
        audit_status = parse_root_review_status()
        rows = parse_readme_results_table()
    except Exception as exc:
        print(f"[FAIL] Governance parse error: {exc}", file=sys.stderr)
        return 1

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
            if audit_status != "APPROVED_FOR_MAIN":
                errors.append(
                    f"{label}: README badge is {badge} but ROOT_REVIEW.md status is {audit_status!r} "
                    "(must be APPROVED_FOR_MAIN)"
                )
            if not has_lean_files(cdir):
                errors.append(
                    f"{label}: README badge is {badge} (Lean 4 formalization) but no .lean files exist; "
                    "use 🟡 for exact-rational / certified LP computer-assisted proofs"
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

    print(
        f"[PASS] Verified {len(rows)} campaign(s) in README.md "
        f"(ROOT_REVIEW.md status: {audit_status})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
