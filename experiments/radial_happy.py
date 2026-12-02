#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy",
# ]
# ///
"""Exact multi-layer radial holographic QEC simulation (25-qubit & 125-qubit trees).

Contracts 2-layer (25 boundary clocks) and 3-layer (125 boundary clocks)
concatenated [[5,1,3]] HaPPY stabilizer trees via exact qubit Choi matrices
(zero approximation; cross-checked against brute-force 512x512 dense evolution
on a 2-layer 9-qubit concatenated repetition code to < 1e-12).

Demonstrates:
1. Brute-force dense-matrix equivalence of hierarchical Choi contraction.
2. 2-layer (25-clock) radial protection and stretched-horizon propagation across
   boundary freeze patterns (k_0, ..., k_4).
3. 3-layer (125-clock) simultaneous coexistence of all three radial zones in one
   exact quantum state:
   - outer rind (r = 2): frozen at frame 0 (F_0 = 1, S = 0);
   - intermediate shell (r = 1): stretched-horizon Quantum Gap (S ~ 0.662);
   - deep core (r = 0): coherently ticking (F_ev = 1, S = 0);
   plus inward horizon migration when two intermediate wedges enter the gap.
4. Maintained fault-detection checks (zero-output and identity-recovery mutations).
"""

from __future__ import annotations

import math
from collections.abc import Callable

import numpy as np

TOL = 1e-10
ChannelFn = Callable[[np.ndarray, list[np.ndarray]], np.ndarray]


# ---------------------------------------------------------------------------
# Linear algebra & verification helpers
# ---------------------------------------------------------------------------


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def kron_all(ops: list[np.ndarray]) -> np.ndarray:
    out = ops[0]
    for op in ops[1:]:
        out = np.kron(out, op)
    return out


def expm_hermitian(H: np.ndarray, coeff: complex = 1.0) -> np.ndarray:
    H_sym = 0.5 * (H + H.conj().T)
    evals, evecs = np.linalg.eigh(H_sym)
    return (evecs * np.exp(coeff * evals)) @ evecs.conj().T


def assert_valid_density_matrix(rho: np.ndarray, label: str, tol: float = TOL) -> None:
    require(
        rho.ndim == 2 and rho.shape[0] == rho.shape[1],
        f"{label}: expected square matrix, got shape {rho.shape}",
    )
    require(bool(np.all(np.isfinite(rho))), f"{label}: non-finite entries")
    herm_err = float(np.linalg.norm(rho - rho.conj().T))
    require(herm_err <= tol, f"{label}: non-Hermitian ({herm_err:.3e})")
    tr_val = complex(np.trace(rho))
    require(
        abs(tr_val - 1.0) <= tol,
        f"{label}: invalid trace Tr(rho) = {tr_val} (expected 1 +/- {tol:.1e})",
    )
    min_eig = float(np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))[0])
    require(min_eig >= -tol, f"{label}: negative eigenvalue {min_eig:.3e}")


def rho_fidelity_pure(rho: np.ndarray, psi: np.ndarray) -> float:
    return float(np.real(np.vdot(psi, rho @ psi)))


def von_neumann_entropy(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-12]
    return float(-np.sum(evals * np.log(evals)))


def apply_kraus(rho: np.ndarray, kraus: list[np.ndarray]) -> np.ndarray:
    out = np.zeros_like(rho)
    for K in kraus:
        out += K @ rho @ K.conj().T
    return out


def apply_single_qubit_channel(
    rho: np.ndarray, n_qubits: int, site: int, kraus_2x2: list[np.ndarray]
) -> np.ndarray:
    """Apply a 1-qubit Kraus channel to qubit `site` of an `n_qubits` operator."""
    dim_left = 1 << site
    dim_right = 1 << (n_qubits - 1 - site)
    reshaped = rho.reshape((dim_left, 2, dim_right, dim_left, 2, dim_right))
    out = np.zeros_like(reshaped)
    for A in kraus_2x2:
        # Contract A on ket qubit axis (1) and A^* on bra qubit axis (4)
        tmp = np.tensordot(A, reshaped, axes=([1], [1]))  # (2, L, R, L, 2, R)
        tmp = np.moveaxis(tmp, 0, 1)  # (L, 2, R, L, 2, R)
        tmp = np.tensordot(A.conj(), tmp, axes=([1], [4]))  # (2, L, 2, R, L, R)
        tmp = np.moveaxis(tmp, 0, 4)  # (L, 2, R, L, 2, R)
        out += tmp
    dim = 1 << n_qubits
    return out.reshape((dim, dim))


def contract_block_to_qubit_kraus(
    V: np.ndarray,
    kraus_rec: list[np.ndarray],
    child_channels: list[list[np.ndarray]],
    channel_fn: ChannelFn | None = None,
    label: str = "block",
) -> list[np.ndarray]:
    """Exactly contract a 1-to-m block code with m child 1-qubit CPTP channels.

    Computes the exact 4x4 Choi matrix J = sum_{a,b} |a><b| (x) N_parent(|a><b|)
    of the induced logical qubit channel N_parent(sigma) = V^dag R((x)_j N_j(V sigma V^dag)) V,
    verifies CPTP validity (Hermitian, PSD, Tr_out(J) = I_2), and returns <= 4
    exact 2x2 Kraus operators.
    """
    fn = apply_kraus if channel_fn is None else channel_fn
    n_qubits = len(child_channels)
    require(
        V.shape == (1 << n_qubits, 2),
        f"{label}: expected V shape ({1 << n_qubits}, 2), got {V.shape}",
    )

    choi = np.zeros((4, 4), dtype=complex)
    for a in range(2):
        for b in range(2):
            e_ab = np.zeros((2, 2), dtype=complex)
            e_ab[a, b] = 1.0
            rho_block = V @ e_ab @ V.conj().T
            for site, ch in enumerate(child_channels):
                rho_block = apply_single_qubit_channel(rho_block, n_qubits, site, ch)
            rho_rec = fn(rho_block, kraus_rec)
            sigma_out = V.conj().T @ rho_rec @ V
            choi[2 * a : 2 * (a + 1), 2 * b : 2 * (b + 1)] = sigma_out

    # Verify CPTP properties of the Choi matrix
    herm_err = float(np.linalg.norm(choi - choi.conj().T))
    require(herm_err <= TOL, f"{label}: Choi matrix non-Hermitian ({herm_err:.3e})")
    choi_sym = 0.5 * (choi + choi.conj().T)
    evals, evecs = np.linalg.eigh(choi_sym)
    require(
        float(evals[0]) >= -TOL,
        f"{label}: Choi matrix not PSD (min eig = {float(evals[0]):.3e})",
    )
    # Trace preservation: Tr_out(J) = I_2
    tr_out = np.zeros((2, 2), dtype=complex)
    for a in range(2):
        for b in range(2):
            tr_out[a, b] = np.trace(choi_sym[2 * a : 2 * (a + 1), 2 * b : 2 * (b + 1)])
    tp_err = float(np.linalg.norm(tr_out - np.eye(2)))
    require(
        tp_err <= TOL,
        f"{label}: induced channel not trace-preserving (||Tr_out(J)-I|| = {tp_err:.3e})",
    )

    kraus_out: list[np.ndarray] = []
    for ev, vec in zip(evals, evecs.T):
        if ev > 1e-14:
            # Column-major reshape matches J = sum_{a,b} |a><b| (x) (A |a><b| A^dag):
            # vec[2*a + c] = A[c, a]
            A = (math.sqrt(float(ev)) * vec).reshape((2, 2)).T
            kraus_out.append(A)

    comp_err = float(np.linalg.norm(sum(A.conj().T @ A for A in kraus_out) - np.eye(2)))
    require(
        comp_err <= TOL,
        f"{label}: extracted Kraus operators failed completeness ({comp_err:.3e})",
    )
    return kraus_out


def evaluate_qubit_channel(
    kraus_2x2: list[np.ndarray],
    c_init: np.ndarray,
    U_target: np.ndarray,
    label: str,
) -> tuple[float, float, float]:
    """Evaluate (F_evolved, F_frame0, S_vN) for a logical 1-qubit channel."""
    rho_in = np.outer(c_init, c_init.conj())
    rho_out = apply_kraus(rho_in, kraus_2x2)
    assert_valid_density_matrix(rho_out, label)
    c_target = U_target @ c_init
    return (
        rho_fidelity_pure(rho_out, c_target),
        rho_fidelity_pure(rho_out, c_init),
        von_neumann_entropy(rho_out),
    )


# ---------------------------------------------------------------------------
# Code builders
# ---------------------------------------------------------------------------


def build_happy_513_code() -> tuple[np.ndarray, list[np.ndarray], np.ndarray]:
    """Build the [[5,1,3]] HaPPY code (V, recovery Kraus, transversal K = S H)."""
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    P_map = {"I": I2, "X": X, "Y": Y, "Z": Z}

    def pstr(s: str) -> np.ndarray:
        return kron_all([P_map[ch] for ch in s])

    gens = [pstr(s) for s in ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]]
    P_code = np.eye(32, dtype=complex)
    for g in gens:
        P_code = P_code @ (0.5 * (np.eye(32, dtype=complex) + g))

    Z_L = pstr("ZZZZZ")
    X_L = pstr("XXXXX")
    P_0 = P_code @ (0.5 * (np.eye(32, dtype=complex) + Z_L))
    evals, evecs = np.linalg.eigh(P_0)
    ket0_L = evecs[:, np.argmax(evals)]
    ket0_L /= np.linalg.norm(ket0_L)
    ket1_L = X_L @ ket0_L
    V = np.column_stack([ket0_L, ket1_L])

    errors: list[np.ndarray] = [np.eye(32, dtype=complex)]
    for site in range(5):
        for p in (X, Y, Z):
            ops = [I2] * 5
            ops[site] = p
            errors.append(kron_all(ops))
    kraus_rec = [P_code @ E.conj().T for E in errors]
    require(
        float(np.linalg.norm(sum(K.conj().T @ K for K in kraus_rec) - np.eye(32)))
        <= TOL,
        "[[5,1,3]] recovery channel not trace-preserving",
    )

    H = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    S = np.diag([1.0, 1j])
    K_gate = S @ H
    return V, kraus_rec, K_gate


def build_repetition_3_code() -> tuple[np.ndarray, list[np.ndarray]]:
    """3-qubit bit-flip code used for brute-force 512x512 dense cross-check."""
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    V = np.zeros((8, 2), dtype=complex)
    V[0, 0] = 1.0
    V[7, 1] = 1.0
    P_code = V @ V.conj().T
    errors = [np.eye(8, dtype=complex)]
    for site in range(3):
        ops = [I2, I2, I2]
        ops[site] = X
        errors.append(kron_all(ops))
    kraus_rec = [P_code @ E.conj().T for E in errors]
    require(
        float(np.linalg.norm(sum(K.conj().T @ K for K in kraus_rec) - np.eye(8)))
        <= TOL,
        "3-qubit repetition recovery channel not trace-preserving",
    )
    return V, kraus_rec


# ---------------------------------------------------------------------------
# 1. Brute-Force Dense Cross-Check (9-Qubit 2-Layer Tree, dim = 512)
# ---------------------------------------------------------------------------


def verify_hierarchical_vs_dense() -> float:
    """Assert hierarchical Choi contraction matches brute-force 512x512 dense evolution."""
    V3, kraus3 = build_repetition_3_code()
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)

    # Non-trivial boundary gates: mix of fractional angles and frozen sites
    u_a = expm_hermitian(X, -0.5j * (0.37 * math.pi))
    u_b = expm_hermitian(X, -0.5j * (0.71 * math.pi))
    leaf_gates = [
        [u_a, u_b, I2],
        [X, u_a, u_b],
        [I2, I2, u_b],
    ]

    # Hierarchical contraction (only 8x8 matrices!)
    outer_chs = [
        contract_block_to_qubit_kraus(
            V3, kraus3, [[g] for g in block], label=f"rep3-outer-{m}"
        )
        for m, block in enumerate(leaf_gates)
    ]
    core_ch = contract_block_to_qubit_kraus(V3, kraus3, outer_chs, label="rep3-core")

    c_init = np.array([0.8, 0.36 + 0.48j], dtype=complex)
    c_init /= np.linalg.norm(c_init)
    rho_hier = apply_kraus(np.outer(c_init, c_init.conj()), core_ch)

    # Brute-force 512x512 dense evolution
    V_outer3 = kron_all([V3, V3, V3])  # (512, 8)
    V_full = V_outer3 @ V3  # (512, 2)
    psi_dense = V_full @ c_init
    U_all9 = kron_all([g for block in leaf_gates for g in block])
    psi_acted = U_all9 @ psi_dense
    rho_dense = np.outer(psi_acted, psi_acted.conj())

    # Apply outer syndrome recovery on each of the 3 disjoint 3-qubit blocks:
    # reshape (8,8,8) and apply kraus3 sequentially per block
    def apply_block3(rho512: np.ndarray, block_idx: int) -> np.ndarray:
        reshaped = rho512.reshape((8, 8, 8, 8, 8, 8))
        out = np.zeros_like(reshaped)
        for K in kraus3:
            tmp = np.tensordot(K, reshaped, axes=([1], [block_idx]))
            tmp = np.moveaxis(tmp, 0, block_idx)
            tmp = np.tensordot(K.conj(), tmp, axes=([1], [3 + block_idx]))
            tmp = np.moveaxis(tmp, 0, 3 + block_idx)
            out += tmp
        return out.reshape((512, 512))

    for b_idx in range(3):
        rho_dense = apply_block3(rho_dense, b_idx)
    # Project into 8-dim inner code space, apply inner recovery, decode to 2-dim bulk
    rho_inner = V_outer3.conj().T @ rho_dense @ V_outer3
    rho_inner_rec = apply_kraus(rho_inner, kraus3)
    rho_dense_bulk = V3.conj().T @ rho_inner_rec @ V3

    assert_valid_density_matrix(rho_hier, "9-qubit hierarchical bulk")
    assert_valid_density_matrix(rho_dense_bulk, "9-qubit dense bulk")
    diff = float(np.linalg.norm(rho_hier - rho_dense_bulk))
    require(
        diff <= TOL,
        f"Hierarchical vs. 512x512 dense cross-check failed: ||drho|| = {diff:.3e}",
    )
    print("=" * 78)
    print("CHECK 1: HIERARCHICAL CHOI CONTRACTION VS. BRUTE-FORCE 512x512 DENSE MATRIX")
    print("=" * 78)
    print(
        f"  2-layer 9-qubit tree ||rho_hier - rho_dense||_F = {diff:.2e} (<= {TOL:.0e}, PASS)"
    )
    return diff


# ---------------------------------------------------------------------------
# 2. 2-Layer (25-Clock) & 3-Layer (125-Clock) Radial [[5,1,3]] HaPPY Trees
# ---------------------------------------------------------------------------


def make_leaf_channel(k_frozen: int, K_gate: np.ndarray) -> list[list[np.ndarray]]:
    I2 = np.eye(2, dtype=complex)
    return [[I2] if j < k_frozen else [K_gate] for j in range(5)]


def run_2layer_radial_happy(
    channel_fn: ChannelFn | None = None,
) -> dict[tuple[int, ...], tuple[float, float, float]]:
    V5, kraus5, K_gate = build_happy_513_code()
    P5 = V5 @ V5.conj().T
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5
    require(
        float(np.linalg.norm(K_l1 @ K_l1.conj().T - np.eye(2))) <= TOL,
        "Layer-1 induced logical K is not unitary",
    )
    K_l1_all = kron_all([K_l1] * 5)
    require(
        float(np.linalg.norm(K_l1_all @ P5 @ K_l1_all.conj().T - P5)) <= TOL,
        "Layer-1 logical K^{\\otimes 5} does not preserve Layer-2 [[5,1,3]] code space",
    )
    K_l2 = V5.conj().T @ K_l1_all @ V5

    c_init = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_init /= np.linalg.norm(c_init)

    # Cache single outer-block channels by k_frozen in {0..5}
    outer_cache: dict[int, list[np.ndarray]] = {}
    outer_stats: dict[int, tuple[float, float, float]] = {}
    for k in range(6):
        ch = contract_block_to_qubit_kraus(
            V5,
            kraus5,
            make_leaf_channel(k, K_gate),
            channel_fn=channel_fn,
            label=f"L1-k{k}",
        )
        outer_cache[k] = ch
        outer_stats[k] = evaluate_qubit_channel(ch, c_init, K_l1, f"L1-eval-k{k}")

    patterns: list[tuple[str, tuple[int, ...], str]] = [
        ("Uniform sparse (5/25)", (1, 1, 1, 1, 1), "exact_core"),
        ("1 outer gap healed (6/25)", (2, 1, 1, 1, 1), "exact_core"),
        ("1 outer wedge frozen (8/25)", (4, 1, 1, 1, 1), "exact_core"),
        ("2 outer gaps -> core gap (7/25)", (2, 2, 1, 1, 1), "gap_core"),
        ("2 outer frozen -> core gap (11/25)", (4, 4, 1, 1, 1), "gap_core"),
        ("4 outer frozen -> core freeze (17/25)", (4, 4, 4, 4, 1), "freeze_core"),
    ]

    print("\n" + "=" * 78)
    print("CHECK 2: 2-LAYER RADIAL [[5,1,3]] TREE (25 BOUNDARY CLOCKS, d=3 -> d=9)")
    print("=" * 78)
    print(
        f"  {'Pattern':37s} | {'(k0..k4)':>15} | {'F_core(ev)':>10} | {'F_core(0)':>10} | {'S_core':>8} | {'assert':>11}"
    )

    results: dict[tuple[int, ...], tuple[float, float, float]] = {}
    for desc, pat, expected in patterns:
        core_ch = contract_block_to_qubit_kraus(
            V5,
            kraus5,
            [outer_cache[k] for k in pat],
            channel_fn=channel_fn,
            label=f"L2-{pat}",
        )
        f_ev, f_0, s_core = evaluate_qubit_channel(
            core_ch, c_init, K_l2, f"L2-eval-{pat}"
        )
        results[pat] = (f_ev, f_0, s_core)
        if expected == "exact_core":
            require(
                abs(f_ev - 1.0) <= TOL and s_core <= TOL,
                f"2-layer {pat}: expected exact core evolution, got F_ev={f_ev:.6f}, S={s_core:.6f}",
            )
            # Also verify outer-block stratification on (2,1,1,1,1) and (4,1,1,1,1)
            if pat == (2, 1, 1, 1, 1):
                require(
                    outer_stats[2][2] > 0.5,
                    f"Expected outer k=2 wedge in Quantum Gap, got S={outer_stats[2][2]:.6f}",
                )
            if pat == (4, 1, 1, 1, 1):
                require(
                    abs(outer_stats[4][1] - 1.0) <= TOL,
                    f"Expected outer k=4 wedge frozen, got F_0={outer_stats[4][1]:.6f}",
                )
        elif expected == "gap_core":
            require(
                s_core > 0.5 and f_ev < 0.9 and f_0 < 0.9,
                f"2-layer {pat}: expected stretched-horizon gap in core, got F_ev={f_ev:.6f}, F_0={f_0:.6f}, S={s_core:.6f}",
            )
        elif expected == "freeze_core":
            require(
                abs(f_0 - 1.0) <= TOL and s_core <= TOL,
                f"2-layer {pat}: expected exact frame-0 core freeze, got F_0={f_0:.6f}, S={s_core:.6f}",
            )
        print(
            f"  {desc:37s} | {str(pat):>15} | {f_ev:>10.6f} | {f_0:>10.6f} | {s_core:>8.6f} | {expected:>11}"
        )

    return results


def run_3layer_radial_happy(channel_fn: ChannelFn | None = None) -> dict[str, object]:
    """Exact 3-layer (125 boundary clocks) tree: simultaneous 3-zone radial stratification."""
    V5, kraus5, K_gate = build_happy_513_code()
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5
    K_l2 = V5.conj().T @ kron_all([K_l1] * 5) @ V5
    K_l3 = V5.conj().T @ kron_all([K_l2] * 5) @ V5

    c_init = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_init /= np.linalg.norm(c_init)

    # Layer r=2 (outer rind) blocks
    ch_outer_tick = contract_block_to_qubit_kraus(
        V5, kraus5, make_leaf_channel(1, K_gate), channel_fn=channel_fn, label="r2-tick"
    )
    ch_outer_freeze = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        make_leaf_channel(4, K_gate),
        channel_fn=channel_fn,
        label="r2-freeze",
    )

    # Layer r=1 (intermediate shell) blocks:
    # - mid_tick: (1,1,1,1,1) -> ticking cleanly
    # - mid_horizon: (4,4,1,1,1) -> 2 frozen outer blocks + 3 ticking -> Quantum Gap shell!
    ch_mid_tick = contract_block_to_qubit_kraus(
        V5, kraus5, [ch_outer_tick] * 5, channel_fn=channel_fn, label="r1-tick"
    )
    ch_mid_horizon = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        [ch_outer_freeze, ch_outer_freeze, ch_outer_tick, ch_outer_tick, ch_outer_tick],
        channel_fn=channel_fn,
        label="r1-horizon",
    )

    # Scenario A (11+20 = 31 frozen clocks of 125, concentrated in wedge 0):
    # Simultaneous 3-zone coexistence: r=2 frozen rind + r=1 stretched horizon + r=0 active core!
    ch_core_3zone = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        [ch_mid_horizon, ch_mid_tick, ch_mid_tick, ch_mid_tick, ch_mid_tick],
        channel_fn=channel_fn,
        label="r0-3zone",
    )
    # Scenario B (2 mid-wedges in stretched horizon -> horizon migrates inward to r=0 core!):
    ch_core_migrated = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        [ch_mid_horizon, ch_mid_horizon, ch_mid_tick, ch_mid_tick, ch_mid_tick],
        channel_fn=channel_fn,
        label="r0-migrated",
    )

    r2_freeze_stats = evaluate_qubit_channel(ch_outer_freeze, c_init, K_l1, "r2-freeze")
    r1_horizon_stats = evaluate_qubit_channel(
        ch_mid_horizon, c_init, K_l2, "r1-horizon"
    )
    r0_core_stats = evaluate_qubit_channel(ch_core_3zone, c_init, K_l3, "r0-core")
    r0_mig_stats = evaluate_qubit_channel(ch_core_migrated, c_init, K_l3, "r0-migrated")

    # Assert simultaneous 3-zone radial coexistence in Scenario A:
    require(
        abs(r2_freeze_stats[1] - 1.0) <= TOL and r2_freeze_stats[2] <= TOL,
        f"r=2 outer rind expected exact freeze, got {r2_freeze_stats}",
    )
    require(
        r1_horizon_stats[2] > 0.5
        and r1_horizon_stats[0] < 0.9
        and r1_horizon_stats[1] < 0.9,
        f"r=1 mid shell expected stretched-horizon Quantum Gap, got {r1_horizon_stats}",
    )
    require(
        abs(r0_core_stats[0] - 1.0) <= TOL and r0_core_stats[2] <= TOL,
        f"r=0 deep core expected exact evolution, got {r0_core_stats}",
    )
    # Assert inward horizon migration in Scenario B:
    require(
        r0_mig_stats[2] > 0.5 and r0_mig_stats[0] < 0.9 and r0_mig_stats[1] < 0.9,
        f"Scenario B expected horizon migration into r=0 core, got {r0_mig_stats}",
    )

    print("\n" + "=" * 78)
    print(
        "CHECK 3: 3-LAYER RADIAL [[5,1,3]] TREE (125 BOUNDARY CLOCKS, d=3 -> 9 -> 27)"
    )
    print("=" * 78)
    print("  Scenario A (1 stretched-horizon mid-wedge, 4 active mid-wedges):")
    print(
        f"    {'Radial Zone':34s} | {'F(evolved)':>10} | {'F(frame 0)':>10} | {'S_vN':>8} | {'phase':>18}"
    )
    for label, stats, phase in [
        ("r=2 Outer Rind (wedge 0,0..1)", r2_freeze_stats, "EXACT FREEZE"),
        ("r=1 Mid Shell  (wedge 0)", r1_horizon_stats, "STRETCHED HORIZON"),
        ("r=0 Deep Core  (center)", r0_core_stats, "EXACT EVOLUTION"),
    ]:
        print(
            f"    {label:34s} | {stats[0]:>10.6f} | {stats[1]:>10.6f} | {stats[2]:>8.6f} | {phase:>18}"
        )
    print(
        "\n  Scenario B (2 stretched-horizon mid-wedges -> horizon migrates inward to r=0):"
    )
    print(
        f"    {'r=0 Deep Core (2 gap wedges)':34s} | {r0_mig_stats[0]:>10.6f} | "
        f"{r0_mig_stats[1]:>10.6f} | {r0_mig_stats[2]:>8.6f} | {'HORIZON IN CORE':>18}"
    )
    return {
        "r2_freeze": r2_freeze_stats,
        "r1_horizon": r1_horizon_stats,
        "r0_core": r0_core_stats,
        "r0_migrated": r0_mig_stats,
    }


def verify_2layer_pattern(
    pat: tuple[int, ...],
    expected: str,
    channel_fn: ChannelFn | None = None,
) -> tuple[float, float, float]:
    """Contract and assert a single 2-layer 25-clock [[5,1,3]] freeze pattern."""
    V5, kraus5, K_gate = build_happy_513_code()
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5
    K_l2 = V5.conj().T @ kron_all([K_l1] * 5) @ V5
    c_init = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_init /= np.linalg.norm(c_init)

    outer_chs = [
        contract_block_to_qubit_kraus(
            V5,
            kraus5,
            make_leaf_channel(k, K_gate),
            channel_fn=channel_fn,
            label=f"L1-k{k}",
        )
        for k in pat
    ]
    core_ch = contract_block_to_qubit_kraus(
        V5, kraus5, outer_chs, channel_fn=channel_fn, label=f"L2-{pat}"
    )
    f_ev, f_0, s_core = evaluate_qubit_channel(core_ch, c_init, K_l2, f"L2-eval-{pat}")
    if expected == "exact_core":
        require(
            abs(f_ev - 1.0) <= TOL and s_core <= TOL,
            f"2-layer {pat}: expected exact core evolution, got F_ev={f_ev:.6f}, S={s_core:.6f}",
        )
    elif expected == "gap_core":
        require(
            s_core > 0.5 and f_ev < 0.9 and f_0 < 0.9,
            f"2-layer {pat}: expected stretched-horizon gap in core, got F_ev={f_ev:.6f}, F_0={f_0:.6f}, S={s_core:.6f}",
        )
    elif expected == "freeze_core":
        require(
            abs(f_0 - 1.0) <= TOL and s_core <= TOL,
            f"2-layer {pat}: expected exact frame-0 core freeze, got F_0={f_0:.6f}, S={s_core:.6f}",
        )
    else:
        raise ValueError(f"Unknown expected phase: {expected}")
    return f_ev, f_0, s_core


def run_fault_detection_tests() -> None:
    print("\n" + "=" * 78)
    print("CHECK 4: MAINTAINED FAULT-DETECTION SELF-TESTS")
    print("=" * 78)

    V5, kraus5, K_gate = build_happy_513_code()
    P5 = V5 @ V5.conj().T

    # 1. Zero-output channel fails Choi trace preservation
    zero_ch: ChannelFn = lambda rho, kraus: np.zeros_like(rho)
    zero_msg = ""
    try:
        contract_block_to_qubit_kraus(
            V5, kraus5, make_leaf_channel(1, K_gate), channel_fn=zero_ch, label="zero"
        )
    except AssertionError as exc:
        zero_msg = str(exc)
    require(
        "not trace-preserving" in zero_msg,
        f"Zero-output channel was not caught by Choi TP check: {zero_msg!r}",
    )
    print(f"  [PASS] Zero-output channel rejected by Choi TP check: {zero_msg}")

    # 2. Raw identity channel (no syndrome recovery) leaves code space -> fails Choi TP check
    id_ch: ChannelFn = lambda rho, kraus: rho.copy()
    id_msg = ""
    try:
        contract_block_to_qubit_kraus(
            V5, kraus5, make_leaf_channel(1, K_gate), channel_fn=id_ch, label="identity"
        )
    except AssertionError as exc:
        id_msg = str(exc)
    require(
        "not trace-preserving" in id_msg,
        f"Identity channel was not caught by Choi TP check: {id_msg!r}",
    )
    print(f"  [PASS] Unrecovered identity channel rejected by Choi TP check: {id_msg}")

    # 3. Valid CPTP code-space depolarizing channel passes Choi TP/PSD checks,
    #    yet MUST fail the production 2-layer exact-core fidelity check!
    depol_ch: ChannelFn = lambda rho, kraus: (np.trace(rho) / 2.0) * P5
    # First confirm it passes Choi CPTP validation at Layer 1:
    contract_block_to_qubit_kraus(
        V5, kraus5, make_leaf_channel(1, K_gate), channel_fn=depol_ch, label="depol-L1"
    )
    depol_msg = ""
    try:
        verify_2layer_pattern((1, 1, 1, 1, 1), "exact_core", channel_fn=depol_ch)
    except AssertionError as exc:
        depol_msg = str(exc)
    require(
        "expected exact core evolution" in depol_msg,
        f"Depolarizing CPTP control was not caught by production 2-layer check: {depol_msg!r}",
    )
    print(
        f"  [PASS] Valid-CPTP wrong-dynamics channel rejected by 2-layer check: {depol_msg}"
    )


def main() -> None:
    verify_hierarchical_vs_dense()
    run_2layer_radial_happy()
    run_3layer_radial_happy()
    run_fault_detection_tests()


if __name__ == "__main__":
    main()
