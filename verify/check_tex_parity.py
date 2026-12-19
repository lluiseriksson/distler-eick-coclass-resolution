#!/usr/bin/env python3
"""Parse real cells and constants from paper/main.tex and verify exact 1-to-1
parity against verify_zero_float.py, hp_check.py, and lean/AuditAxioms.lean.
Also audits prose for zero dashes and canonical author spelling.
"""

import json
import os
import re
import subprocess
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")
AUDIT_PATH = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")


def strip_texttt(s: str) -> str:
    return re.sub(r"\\texttt\{[^{}]*\}", "", s)


def extract_table_body(tex: str, label: str) -> str:
    m = re.search(rf"\\label\{{{re.escape(label)}\}}.*?\\begin\{{tabular\}}(.*?)\\end\{{tabular\}}", tex, re.S)
    assert m is not None, f"Table {label} not found"
    return m.group(1)


def main() -> int:
    tex = open(TEX_PATH, "r", encoding="utf-8").read()

    # 1. Single documentclass and canonical author spelling (no tilde)
    assert tex.count(r"\documentclass") == 1
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex

    # 2. Zero dashes in prose (outside \texttt{...} CLI flags)
    prose = strip_texttt(tex)
    for bad in ["--", "\u2013", "\u2014"]:
        assert bad not in prose, f"Forbidden dash {bad!r} found in prose!"

    # 3. Run verify_zero_float.py and parse live JSON
    vzf_out = subprocess.check_output(
        [sys.executable, os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")],
        text=True,
    )
    vzf = json.loads(vzf_out)
    assert vzf["status"] == "ZERO_FLOAT_ALL_PASS"

    # 4. Parse Table 1 (tab:coclass2) real cells and match verify_zero_float.py
    t1 = extract_table_body(tex, "tab:coclass2")
    t1_rows = {}
    for line in t1.splitlines():
        if "&" not in line or "Triple" in line:
            continue
        cells = [c.strip().rstrip("\\").strip() for c in line.split("&")]
        if len(cells) != 5:
            continue
        tri_m = re.search(r"\((\d),(\d),(\d)\)", cells[0])
        assert tri_m, f"Bad triple cell: {cells[0]}"
        tri_key = str((int(tri_m.group(1)), int(tri_m.group(2)), int(tri_m.group(3))))
        comm = cells[1] == "Yes"
        dim_v2 = int(cells[2].strip("$"))
        dim_al = int(cells[3].strip("$"))
        dim_ar = int(cells[4].strip("$").rstrip("\\").strip())
        t1_rows[tri_key] = {
            "commutative": comm,
            "dim_V2": dim_v2,
            "dim_AnnL": dim_al,
            "dim_AnnR": dim_ar,
        }
    assert len(t1_rows) == 5, f"Expected 5 rows in tab:coclass2, got {len(t1_rows)}"
    assert t1_rows == vzf["coclass2"]["coclass2_quotient_invariants_j4_F3"]

    # 5. Parse Table 2 (tab:summary) uniform bound cells for r=0,1,2,3
    t2 = extract_table_body(tex, "tab:summary")
    t2_bounds = {}
    for line in t2.splitlines():
        if "&" not in line or "Coclass" in line:
            continue
        cells = [c.strip().rstrip("\\").strip() for c in line.split("&")]
        if len(cells) != 4:
            continue
        r_m = re.fullmatch(r"\$(\d)\$", cells[0])
        if r_m:
            r_val = r_m.group(1)
            b_str = cells[1].strip("$")
            if b_str.isdigit():
                t2_bounds[r_val] = int(b_str)
    for r_key in ["0", "1", "2", "3"]:
        assert t2_bounds[r_key] == vzf["uniform_bounds"]["uniform_bounds_r0_to_6"][r_key]

    # 6. Verify all 27 Lean theorem names in AuditAxioms.lean are referenced in Table 4 (tab:lean)
    audit_txt = open(AUDIT_PATH, "r", encoding="utf-8").read()
    audited_thms = re.findall(r"#print axioms CoclassResolution\.([A-Za-z0-9_]+)", audit_txt)
    assert len(audited_thms) == 27
    t4 = extract_table_body(tex, "tab:lean")
    t4_unescaped = t4.replace(r"\_", "_")
    # Check each theorem base or suffix appears in tab:lean
    for thm in audited_thms:
        if thm in t4_unescaped:
            continue
        # Handle grouped abbreviations like uniform_bound_r0, _r1, _r2, _r3
        found_suffix = False
        for pref in ["uniform_bound_", "sum_sq_anisotropic_", "integer_congruence_", "det_A", "det_P"]:
            if thm.startswith(pref):
                suf = "_" + thm.split("_")[-1]
                if suf in t4_unescaped or thm[len(pref)-1:] in t4_unescaped:
                    found_suffix = True
                    break
        assert found_suffix, f"Lean theorem {thm} missing from Table 4 (tab:lean)!"

    print(json.dumps({
        "tex_documentclass_count": 1,
        "prose_dashes": 0,
        "tab_coclass2_rows_matched": len(t1_rows),
        "tab_summary_bounds_matched": t2_bounds,
        "lean_audited_theorems_matched": len(audited_thms),
        "status": "TEX_PARITY_ALL_PASS",
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
