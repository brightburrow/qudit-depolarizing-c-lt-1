#!/usr/bin/env bash
set -euo pipefail

LEAN_TOOLCHAIN="${LEAN_TOOLCHAIN:-leanprover/lean4:v4.33.1}"
LEAN_CMD="elan run ${LEAN_TOOLCHAIN} lean"

echo "=== Lean 4 version ==="
${LEAN_CMD} --version

echo "=== Checking standalone proofs ==="
for f in lean/QuditDepolCore.lean lean/QuditDepolAllD.lean lean/QuditDepolQutrit.lean lean/QuditDepolFull.lean; do
  echo "  -> $f"
  ${LEAN_CMD} "$f"
done

echo "=== Axiom audit ==="
python3 - <<'EOF'
import subprocess, tempfile, os
tc = os.environ.get("LEAN_TOOLCHAIN", "leanprover/lean4:v4.33.1")
checks = [
    ("lean/QuditDepolFull.lean", [
        "QuditDepolFull.depol_params_valid",
        "QuditDepolFull.build_rho0_eq", "QuditDepolFull.build_M0_eq",
        "QuditDepolFull.sylvester0_ok", "QuditDepolFull.sylvester1_ok", "QuditDepolFull.sylvester2_ok",
        "QuditDepolFull.M3_is_zero", "QuditDepolFull.total_SA_eq_PQ",
        "QuditDepolFull.end_to_end_SA_gt_one_all_d",
    ]),
    ("lean/QuditDepolQutrit.lean", [
        "QuditDepolQutrit.qutrit_params_valid",
        "QuditDepolQutrit.sylvester0_ok", "QuditDepolQutrit.sylvester1_ok", "QuditDepolQutrit.sylvester2_ok",
        "QuditDepolQutrit.M3_is_zero", "QuditDepolQutrit.qutrit_beats_q1",
    ]),
    ("lean/QuditDepolCore.lean", [
        "QuditDepol.one_use_exact_diff", "QuditDepol.one_use_beats_half_minus_one_over_d",
        "QuditDepol.S0_universal_identity", "QuditDepol.witness_2_7_cstar_lt_99115",
        "QuditDepol.ppt_obstruction",
    ]),
    ("lean/QuditDepolAllD.lean", [
        "QuditDepolAllD.P_c99115_shift_eq", "QuditDepolAllD.Q_c99115_shift_eq",
        "QuditDepolAllD.all_d_witness_c99115",
    ]),
]
for fname, thms in checks:
    code = open(fname).read() + "\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(code); path = tf.name
    r = subprocess.run(["elan", "run", tc, "lean", path], capture_output=True, text=True)
    os.unlink(path)
    assert r.returncode == 0, f"Failed {fname}: {r.stdout}\n{r.stderr}"
    for line in r.stdout.strip().splitlines():
        assert "sorryAx" not in line and "ofReduceBool" not in line, f"Bad axiom: {line}"
    print(f"OK {fname}")
    print(r.stdout.strip())
EOF
echo "ALL LEAN 4 CHECKS PASSED."
