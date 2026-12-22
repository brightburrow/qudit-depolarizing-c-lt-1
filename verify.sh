#!/usr/bin/env bash
set -euo pipefail

LEAN_TOOLCHAIN="${LEAN_TOOLCHAIN:-leanprover/lean4:v4.33.1}"
LEAN_CMD="elan run ${LEAN_TOOLCHAIN} lean"

echo "=== Lean 4 version ==="
${LEAN_CMD} --version

echo "=== Checking standalone proofs ==="
for f in lean/QuditDepolCore.lean lean/QuditDepolAllD.lean lean/QuditDepolQutrit.lean lean/QuditDepolFull.lean lean/QuditDepolBeatQ1Small.lean lean/QuditDepolBeatQ1Tail.lean lean/QuditDepolK4.lean; do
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
    ("lean/QuditDepolBeatQ1Small.lean", [
        f"QuditDepolBeatQ1Small.D{dd}.{nm}"
        for dd in range(2, 16)
        for nm in ("q_gt_q1", "params_valid", "build_ok", "sylv_ok", "trace_ok", "SA_gt_one")
    ]),
    ("lean/QuditDepolBeatQ1Tail.lean", [
        "QuditDepolBeatQ1Tail.q22_in_interval_and_gt_q1",
        "QuditDepolBeatQ1Tail.depol_params_valid",
        "QuditDepolBeatQ1Tail.build_rho0_eq", "QuditDepolBeatQ1Tail.build_M0_eq",
        "QuditDepolBeatQ1Tail.build_rho1_eq", "QuditDepolBeatQ1Tail.build_M1_eq",
        "QuditDepolBeatQ1Tail.build_rho2_eq", "QuditDepolBeatQ1Tail.build_M2_eq",
        "QuditDepolBeatQ1Tail.sylvester0_ok", "QuditDepolBeatQ1Tail.sylvester1_ok", "QuditDepolBeatQ1Tail.sylvester2_ok",
        "QuditDepolBeatQ1Tail.trace0_eq", "QuditDepolBeatQ1Tail.trace1_eq", "QuditDepolBeatQ1Tail.trace2_eq",
        "QuditDepolBeatQ1Tail.M3_is_zero",
        "QuditDepolBeatQ1Tail.total_SA_eq_PQ_eval",
        "QuditDepolBeatQ1Tail.beats_q1_for_ge_16",
    ]),
    ("lean/QuditDepolK4.lean", [
        f"QuditDepolK4.D{dd}.{nm}"
        for dd in (5, 6, 7, 8)
        for nm in ("params_valid", "orth_ok", "eq1_violation", *(f"mask{m}_ok" for m in range(15)))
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
        assert "sorryAx" not in line and "ofReduceBool" not in line and "ofTrustCompiler" not in line, f"Bad axiom: {line}"
    print(f"OK {fname}")
    print(r.stdout.strip())
EOF
echo "ALL LEAN 4 CHECKS PASSED."
