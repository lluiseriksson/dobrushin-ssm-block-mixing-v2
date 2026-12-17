"""Pytest suite (strict zero-float, pytest -W error) mirroring all 5 Lean 4.36.0
modules of ARR-2026-7APPCT8GM198ERNP v2."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as vzf


def test_ast_zero_float_audit() -> None:
    res = vzf.audit_zero_float([
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_dobrushin_ssm.py",
    ])
    assert res["status"] == "PASS"
    assert res["float_violations"] == 0


def test_suite_1_dobrushin_core() -> None:
    res = vzf.suite_1_dobrushin_core()
    assert res["status"] == "PASS"
    assert res["D_0_3"] == "3/55"
    assert res["alpha_dob"] == "2/3"


def test_suite_2_spatial_mixing_thermo() -> None:
    res = vzf.suite_2_spatial_mixing_thermo()
    assert res["status"] == "PASS"
    assert res["alpha_r"] == "8/9"
    assert res["subvolumes_checked"] == 15


def test_suite_3_block_dynamics_spectral_gap() -> None:
    res = vzf.suite_3_block_dynamics_spectral_gap()
    assert res["status"] == "PASS"
    assert res["ssm_kernel_ratio_exact"] == "eps"
    assert res["uniform_cmix_upper_bound"] == "5/3"
    assert res["prod_12_scales_le_bound"] is True


def test_suite_4_complete_analyticity_obstructions() -> None:
    res = vzf.suite_4_complete_analyticity_obstructions()
    assert res["status"] == "PASS"
    assert res["bethe_m_star"] == "4/5"
    assert res["deco_lipschitz_const"] == "7605/31684"
    assert res["noncompact_midpoint_jump"] == "1/2"


def test_suite_5_v1_adjudication_and_synthesis() -> None:
    res = vzf.suite_5_v1_adjudication_and_synthesis()
    assert res["status"] == "PASS"
    assert res["v1_rmk52_var_global"] == "7/64"
    assert res["v1_rmk52_var_given_Y0"] == "1/4"


def test_full_summary_export() -> None:
    res = vzf.run_all()
    assert res["ast_zero_float_audit"]["float_violations"] == 0
    assert (REPO_ROOT / "data" / "verification_summary.json").exists()
