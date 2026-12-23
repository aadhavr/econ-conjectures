#!/usr/bin/env python3
"""
Cinna-style README & Campaign Verification Compliance Checker.

Verifies that:
1. Every campaign listed in README.md exists under campaigns/<slug>/ and has all
   required governance artifacts (SPEC.md, oracle.py, verify.py, verification.json,
   PROOF.md, PRIOR_AUDIT.md, MORNING_REPORT.md).
2. verification.json reports overall_status == "PASS", exact_rational_verified == True,
   and matching SHA-256 hashes for immutable SPEC.md and oracle.py.
3. README.md verification badge matches both verification.json and ROOT_REVIEW.md
   audit status:
     - ✅ requires overall_status == "PASS" AND ROOT_REVIEW.md == APPROVED_FOR_MAIN
     - 🧪 requires overall_status == "PASS" AND ROOT_REVIEW.md == PENDING_EXTERNAL_AUDIT
     - ⬜ is allowed for incomplete/in-progress entries.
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


def parse_readme_table() -> list[dict[str, str]]:
    if not README_PATH.exists():
        raise RuntimeError("Missing README.md")
    lines = README_PATH.read_text(encoding="utf-8").splitlines()
    rows: list[dict[str, str]] = []
    in_table = False
    headers: list[str] = []
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("|") and "Campaign" in stripped and "Slug" in stripped:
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
        raise RuntimeError("No Campaigns table found in README.md")
    return rows


def extract_slug(cell: str) -> str:
    m = re.search(r"`([a-z0-9_]+)`", cell)
    if m:
        return m.group(1)
    return cell.strip()


def main() -> int:
    errors: list[str] = []
    try:
        audit_status = parse_root_review_status()
        rows = parse_readme_table()
    except Exception as exc:
        print(f"[FAIL] Governance parse error: {exc}", file=sys.stderr)
        return 1

    listed_slugs: set[str] = set()
    for row in rows:
        campaign_id = row.get("Campaign", "?")
        slug = extract_slug(row.get("Slug", ""))
        badge = row.get("Verified", "").strip()
        listed_slugs.add(slug)

        cdir = CAMPAIGNS_DIR / slug
        if not cdir.is_dir():
            errors.append(f"{campaign_id} ({slug}): directory {cdir} does not exist")
            continue

        if badge == "⬜":
            continue

        for fname in REQUIRED_FILES:
            fpath = cdir / fname
            if not fpath.is_file():
                errors.append(f"{campaign_id} ({slug}): missing required file {fname}")

        vpath = cdir / "verification.json"
        if not vpath.is_file():
            continue

        try:
            vdata = json.loads(vpath.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{campaign_id} ({slug}): invalid verification.json: {exc}")
            continue

        overall = vdata.get("overall_status")
        exact_ok = vdata.get("exact_rational_verified")
        if overall != "PASS":
            errors.append(f"{campaign_id} ({slug}): verification.json overall_status={overall!r} != 'PASS'")
        if exact_ok is not True:
            errors.append(f"{campaign_id} ({slug}): verification.json exact_rational_verified={exact_ok!r} != True")

        # Verify immutable anchor file hashes
        hashes = vdata.get("immutable_hashes", {})
        for anchor in ("SPEC.md", "oracle.py"):
            apath = cdir / anchor
            if apath.is_file():
                actual = sha256_file(apath)
                recorded = hashes.get(anchor)
                if recorded != actual:
                    errors.append(
                        f"{campaign_id} ({slug}): SHA-256 mismatch for immutable {anchor}: "
                        f"recorded={recorded}, actual={actual}"
                    )

        # Verify badge consistency with ROOT_REVIEW.md
        if badge == "✅":
            if audit_status != "APPROVED_FOR_MAIN":
                errors.append(
                    f"{campaign_id} ({slug}): README badge is ✅ but ROOT_REVIEW.md status is {audit_status!r} "
                    "(must be APPROVED_FOR_MAIN)"
                )
        elif badge == "🧪":
            if audit_status != "PENDING_EXTERNAL_AUDIT":
                errors.append(
                    f"{campaign_id} ({slug}): README badge is 🧪 but ROOT_REVIEW.md status is {audit_status!r} "
                    "(expected PENDING_EXTERNAL_AUDIT)"
                )
        else:
            errors.append(f"{campaign_id} ({slug}): unrecognized Verified badge {badge!r} (use ✅, 🧪, or ⬜)")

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
