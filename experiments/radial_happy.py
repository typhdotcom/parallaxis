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
   boundary freeze patterns (k_0, ..., k_4), certified at the full-channel level.
3. 3-layer (125-clock) simultaneous three-zone radial channel stratification
   composed in one boundary pattern:
   - outer rind (r = 2): exact identity (frame-0 freeze) channel, ||J - J(I)||_F = 0;
   - intermediate shell (r = 1): strictly non-unitary stretched-horizon channel
     (normalized Choi spectrum [3/16, 3/16, 3/16, 7/16]);
   - deep core (r = 0): exact coherent logical tick channel, ||J - J(K_L3)||_F = 0;
   plus inward horizon migration when two intermediate wedges enter the gap.
   Explicitly separates full-channel certificates, actual encoded-tree wire
   marginals at named decoding cuts (where both internal shells carry I/2 with
   entropy ln 2), and standalone pure-input channel probes.
4. Maintained fault-detection and discriminating controls (zero-output,
   unrecovered identity, valid-CPTP depolarizing 2-layer failure, and I/2-preserving
   depolarizing rejection by coherent Choi certificates).
"""

from __future__ import annotations

import math
from collections.abc import Callable

import numpy as np

TOL = 1e-10
ChannelFn = Callable[[np.ndarray, list[np.ndarray]], np.ndarray]


# ---------------------------------------------------------------------------
# Linear algebra, Choi-channel, and verification helpers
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


def partial_trace_single_qubit(
    rho: np.ndarray, n_qubits: int, keep_site: int
) -> np.ndarray:
    """Trace out all qubits except `keep_site` from an `n_qubits` density matrix."""
    require(
        0 <= keep_site < n_qubits,
        f"Invalid keep_site {keep_site} for {n_qubits} qubits",
    )
    reshaped = rho.reshape([2] * (2 * n_qubits))
    cur_n = n_qubits
    for idx in sorted((i for i in range(n_qubits) if i != keep_site), reverse=True):
        reshaped = np.trace(reshaped, axis1=idx, axis2=idx + cur_n)
        cur_n -= 1
    return reshaped.reshape((2, 2))


def qubit_channel_choi(kraus_2x2: list[np.ndarray]) -> np.ndarray:
    """Return unnormalized Choi matrix J(N) = sum_{a,b} |a><b| (x) N(|a><b|)."""
    choi = np.zeros((4, 4), dtype=complex)
    for a in range(2):
        for b in range(2):
            e_ab = np.zeros((2, 2), dtype=complex)
            e_ab[a, b] = 1.0
            choi[2 * a : 2 * (a + 1), 2 * b : 2 * (b + 1)] = apply_kraus(
                e_ab, kraus_2x2
            )
    return choi


def choi_unitary_residual(kraus_2x2: list[np.ndarray], U: np.ndarray) -> float:
    """Frobenius distance ||J(N) - J(U)||_F between a qubit channel and unitary U."""
    return float(
        np.linalg.norm(qubit_channel_choi(kraus_2x2) - qubit_channel_choi([U]))
    )


def normalized_choi_spectrum(
    kraus_2x2: list[np.ndarray], label: str
) -> tuple[np.ndarray, float]:
    """Return (sorted eigenvalues, von Neumann entropy) of Phi(N) = J(N) / 2."""
    phi = 0.5 * qubit_channel_choi(kraus_2x2)
    assert_valid_density_matrix(phi, f"normalized Choi ({label})")
    evals = np.linalg.eigvalsh(0.5 * (phi + phi.conj().T))
    evals = np.clip(evals, 0.0, 1.0)
    return evals, von_neumann_entropy(phi)


def assert_channel_matches_unitary(
    kraus_2x2: list[np.ndarray], U: np.ndarray, label: str, tol: float = TOL
) -> tuple[float, float]:
    """Certify at full-channel level that N equals unitary conjugation by U."""
    res = choi_unitary_residual(kraus_2x2, U)
    _, s_choi = normalized_choi_spectrum(kraus_2x2, label)
    require(
        res <= tol,
        f"{label}: Choi unitary residual ||J(N)-J(U)||_F = {res:.3e} (expected <= {tol:.1e})",
    )
    require(
        s_choi <= tol,
        f"{label}: Choi entropy S(Phi(N)) = {s_choi:.3e} (expected 0 for unitary channel)",
    )
    return res, s_choi


def assert_channel_nonunitary(
    kraus_2x2: list[np.ndarray],
    U_tick: np.ndarray,
    label: str,
    tol: float = TOL,
) -> tuple[np.ndarray, float, float, float]:
    """Certify that a qubit channel is strictly non-unitary (far from I and U_tick)."""
    I2 = np.eye(2, dtype=complex)
    evals, s_choi = normalized_choi_spectrum(kraus_2x2, label)
    res_id = choi_unitary_residual(kraus_2x2, I2)
    res_tick = choi_unitary_residual(kraus_2x2, U_tick)
    rank = int(np.sum(evals > 1e-6))
    require(
        rank >= 2 and s_choi > 0.5,
        f"{label}: expected non-unitary channel (rank>=2, S_Choi>0.5), got rank={rank}, S_Choi={s_choi:.6f}",
    )
    require(
        res_id > 0.5 and res_tick > 0.5,
        f"{label}: expected distance >0.5 from both I and tick unitary, got ({res_id:.4f}, {res_tick:.4f})",
    )
    return evals, s_choi, res_id, res_tick


def apply_single_qubit_channel(
    rho: np.ndarray, n_qubits: int, site: int, kraus_2x2: list[np.ndarray]
) -> np.ndarray:
    """Apply a 1-qubit Kraus channel to qubit `site` of an `n_qubits` operator."""
    dim_left = 1 << site
    dim_right = 1 << (n_qubits - 1 - site)
    reshaped = rho.reshape((dim_left, 2, dim_right, dim_left, 2, dim_right))
    out = np.zeros_like(reshaped)
    for A in kraus_2x2:
        tmp = np.tensordot(A, reshaped, axes=([1], [1]))
        tmp = np.moveaxis(tmp, 0, 1)
        tmp = np.tensordot(A.conj(), tmp, axes=([1], [4]))
        tmp = np.moveaxis(tmp, 0, 4)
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

    herm_err = float(np.linalg.norm(choi - choi.conj().T))
    require(herm_err <= TOL, f"{label}: Choi matrix non-Hermitian ({herm_err:.3e})")
    choi_sym = 0.5 * (choi + choi.conj().T)
    evals, evecs = np.linalg.eigh(choi_sym)
    require(
        float(evals[0]) >= -TOL,
        f"{label}: Choi matrix not PSD (min eig = {float(evals[0]):.3e})",
    )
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
            A = (math.sqrt(float(ev)) * vec).reshape((2, 2)).T
            kraus_out.append(A)

    comp_err = float(np.linalg.norm(sum(A.conj().T @ A for A in kraus_out) - np.eye(2)))
    require(
        comp_err <= TOL,
        f"{label}: extracted Kraus operators failed completeness ({comp_err:.3e})",
    )
    return kraus_out


def evaluate_pure_probe(
    kraus_2x2: list[np.ndarray],
    c_init: np.ndarray,
    U_target: np.ndarray,
    label: str,
) -> tuple[float, float, float]:
    """Evaluate (F_evolved, F_frame0, S_vN) on a standalone pure input |c_init><c_init|."""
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

    u_a = expm_hermitian(X, -0.5j * (0.37 * math.pi))
    u_b = expm_hermitian(X, -0.5j * (0.71 * math.pi))
    leaf_gates = [
        [u_a, u_b, I2],
        [X, u_a, u_b],
        [I2, I2, u_b],
    ]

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

    V_outer3 = kron_all([V3, V3, V3])
    V_full = V_outer3 @ V3
    psi_dense = V_full @ c_init
    U_all9 = kron_all([g for block in leaf_gates for g in block])
    psi_acted = U_all9 @ psi_dense
    rho_dense = np.outer(psi_acted, psi_acted.conj())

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
) -> dict[str, object]:
    V5, kraus5, K_gate = build_happy_513_code()
    I2 = np.eye(2, dtype=complex)
    P5 = V5 @ V5.conj().T
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5
    require(
        float(np.linalg.norm(K_l1 @ K_l1.conj().T - I2)) <= TOL,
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

    outer_cache: dict[int, list[np.ndarray]] = {}
    outer_pure_probes: dict[int, tuple[float, float, float]] = {}
    for k in range(6):
        ch = contract_block_to_qubit_kraus(
            V5,
            kraus5,
            make_leaf_channel(k, K_gate),
            channel_fn=channel_fn,
            label=f"L1-k{k}",
        )
        outer_cache[k] = ch
        outer_pure_probes[k] = evaluate_pure_probe(
            ch, c_init, K_l1, f"L1-pure-probe-k{k}"
        )

    # Full-channel certificates on outer wedges (independent of encoded wire marginal I/2)
    assert_channel_matches_unitary(outer_cache[1], K_l1, "L1-k1-tick")
    assert_channel_nonunitary(outer_cache[2], K_l1, "L1-k2-gap")
    assert_channel_matches_unitary(outer_cache[4], I2, "L1-k4-freeze")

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
        f"  {'Pattern':37s} | {'(k0..k4)':>15} | {'F_core(ev)':>10} | "
        f"{'F_core(0)':>10} | {'S_core':>8} | {'S_Choi':>8} | {'assert':>11}"
    )

    core_results: dict[tuple[int, ...], tuple[float, float, float, float]] = {}
    for desc, pat, expected in patterns:
        core_ch = contract_block_to_qubit_kraus(
            V5,
            kraus5,
            [outer_cache[k] for k in pat],
            channel_fn=channel_fn,
            label=f"L2-{pat}",
        )
        # Core receives the pure bulk input |c_init><c_init| directly
        f_ev, f_0, s_core = evaluate_pure_probe(core_ch, c_init, K_l2, f"L2-core-{pat}")
        if expected == "exact_core":
            _, s_choi = assert_channel_matches_unitary(core_ch, K_l2, f"L2-{pat}")
            require(
                abs(f_ev - 1.0) <= TOL and s_core <= TOL,
                f"2-layer {pat}: expected exact core evolution, got F_ev={f_ev:.6f}, S={s_core:.6f}",
            )
        elif expected == "gap_core":
            _, s_choi, _, _ = assert_channel_nonunitary(core_ch, K_l2, f"L2-{pat}")
            require(
                s_core > 0.5 and f_ev < 0.9 and f_0 < 0.9,
                f"2-layer {pat}: expected stretched-horizon gap in core, got F_ev={f_ev:.6f}, F_0={f_0:.6f}, S={s_core:.6f}",
            )
        elif expected == "freeze_core":
            _, s_choi = assert_channel_matches_unitary(core_ch, I2, f"L2-{pat}")
            require(
                abs(f_0 - 1.0) <= TOL and s_core <= TOL,
                f"2-layer {pat}: expected exact frame-0 core freeze, got F_0={f_0:.6f}, S={s_core:.6f}",
            )
        core_results[pat] = (f_ev, f_0, s_core, s_choi)
        print(
            f"  {desc:37s} | {str(pat):>15} | {f_ev:>10.6f} | {f_0:>10.6f} | "
            f"{s_core:>8.6f} | {s_choi:>8.6f} | {expected:>11}"
        )

    return {
        "core_results": core_results,
        "outer_pure_probes": outer_pure_probes,
    }


def run_3layer_radial_happy(channel_fn: ChannelFn | None = None) -> dict[str, object]:
    """Exact 3-layer (125 boundary clocks) tree: channel certificates + tree marginals."""
    V5, kraus5, K_gate = build_happy_513_code()
    I2 = np.eye(2, dtype=complex)
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5
    K_l2 = V5.conj().T @ kron_all([K_l1] * 5) @ V5
    K_l3 = V5.conj().T @ kron_all([K_l2] * 5) @ V5

    c_init = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_init /= np.linalg.norm(c_init)
    rho_core_in = np.outer(c_init, c_init.conj())

    # Layer r=2 (outer rind) induced channels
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

    # Layer r=1 (intermediate shell) induced channels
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

    # Scenario A: 1 stretched-horizon mid-wedge + 4 ticking mid-wedges -> core heals
    ch_core_3zone = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        [ch_mid_horizon, ch_mid_tick, ch_mid_tick, ch_mid_tick, ch_mid_tick],
        channel_fn=channel_fn,
        label="r0-3zone",
    )
    # Scenario B: 2 stretched-horizon mid-wedges -> horizon migrates inward to core
    ch_core_migrated = contract_block_to_qubit_kraus(
        V5,
        kraus5,
        [ch_mid_horizon, ch_mid_horizon, ch_mid_tick, ch_mid_tick, ch_mid_tick],
        channel_fn=channel_fn,
        label="r0-migrated",
    )

    # --- (A) Full-channel (Choi) certificates on the composed radial channels ---
    r2_freeze_res, r2_freeze_s_choi = assert_channel_matches_unitary(
        ch_outer_freeze, I2, "r2-outer-freeze vs I"
    )
    r1_tick_res, r1_tick_s_choi = assert_channel_matches_unitary(
        ch_mid_tick, K_l2, "r1-mid-tick vs K_l2"
    )
    r1_hor_evals, r1_hor_s_choi, r1_hor_res_id, r1_hor_res_tick = (
        assert_channel_nonunitary(ch_mid_horizon, K_l2, "r1-mid-horizon")
    )
    expected_hor_spec = np.array([0.1875, 0.1875, 0.1875, 0.4375])
    require(
        float(np.linalg.norm(r1_hor_evals - expected_hor_spec)) <= TOL,
        f"r1-mid-horizon Choi spectrum mismatch: got {r1_hor_evals}, expected {expected_hor_spec}",
    )
    r0_core_res, r0_core_s_choi = assert_channel_matches_unitary(
        ch_core_3zone, K_l3, "r0-core-3zone vs K_l3"
    )
    r0_mig_evals, r0_mig_s_choi, _, _ = assert_channel_nonunitary(
        ch_core_migrated, K_l3, "r0-core-migrated"
    )

    # --- (B) Actual encoded-tree internal wire marginals at named decoding cuts ---
    # Cut r=1 (before r=0 parent recovery): single wire marginal of V5 |c_init><c_init| V5^dag
    rho_mid_in = partial_trace_single_qubit(
        V5 @ rho_core_in @ V5.conj().T, n_qubits=5, keep_site=0
    )
    # Cut r=2 (before r=1 parent recovery): single wire marginal of V5 rho_mid_in V5^dag
    rho_outer_in = partial_trace_single_qubit(
        V5 @ rho_mid_in @ V5.conj().T, n_qubits=5, keep_site=0
    )
    assert_valid_density_matrix(rho_mid_in, "tree-input r=1 wire marginal")
    assert_valid_density_matrix(rho_outer_in, "tree-input r=2 wire marginal")

    mid_in_dev = float(np.linalg.norm(rho_mid_in - 0.5 * I2))
    outer_in_dev = float(np.linalg.norm(rho_outer_in - 0.5 * I2))
    require(
        mid_in_dev <= TOL and outer_in_dev <= TOL,
        f"Expected maximally mixed internal tree inputs I/2, got deviations ({outer_in_dev:.3e}, {mid_in_dev:.3e})",
    )

    rho_outer_tree_out = apply_kraus(rho_outer_in, ch_outer_freeze)
    rho_mid_tree_out = apply_kraus(rho_mid_in, ch_mid_horizon)
    rho_core_tree_out = apply_kraus(rho_core_in, ch_core_3zone)
    assert_valid_density_matrix(rho_outer_tree_out, "tree-output r=2 freeze cut")
    assert_valid_density_matrix(rho_mid_tree_out, "tree-output r=1 horizon cut")
    assert_valid_density_matrix(rho_core_tree_out, "tree-output r=0 core cut")

    s_outer_tree = von_neumann_entropy(rho_outer_tree_out)
    s_mid_tree = von_neumann_entropy(rho_mid_tree_out)
    s_core_tree = von_neumann_entropy(rho_core_tree_out)
    ov_outer_tree = rho_fidelity_pure(rho_outer_tree_out, c_init)
    ov_mid_tree = rho_fidelity_pure(rho_mid_tree_out, c_init)
    f_core_tree_ev = rho_fidelity_pure(rho_core_tree_out, K_l3 @ c_init)

    # Assert marginal-blindness counterexample: both internal shells stay I/2 (entropy ln 2, overlap 0.5)
    # despite distinct channel phases (identity vs. non-unitary horizon)
    require(
        abs(s_outer_tree - math.log(2)) <= TOL and abs(s_mid_tree - math.log(2)) <= TOL,
        f"Expected actual tree-input shell entropies = ln 2, got ({s_outer_tree:.6f}, {s_mid_tree:.6f})",
    )
    require(
        abs(ov_outer_tree - 0.5) <= TOL and abs(ov_mid_tree - 0.5) <= TOL,
        f"Expected actual tree-input overlaps with c_init = 0.5, got ({ov_outer_tree:.6f}, {ov_mid_tree:.6f})",
    )
    require(
        abs(f_core_tree_ev - 1.0) <= TOL and s_core_tree <= TOL,
        f"Expected actual core output F_ev=1, S=0, got ({f_core_tree_ev:.6f}, {s_core_tree:.6f})",
    )

    # --- (C) Standalone pure-input channel probes (explicitly separated from tree states) ---
    probe_r2_freeze = evaluate_pure_probe(
        ch_outer_freeze, c_init, K_l1, "standalone-probe-r2-freeze"
    )
    probe_r1_horizon = evaluate_pure_probe(
        ch_mid_horizon, c_init, K_l2, "standalone-probe-r1-horizon"
    )
    probe_r0_core = evaluate_pure_probe(
        ch_core_3zone, c_init, K_l3, "standalone-probe-r0-core"
    )
    probe_r0_migrated = evaluate_pure_probe(
        ch_core_migrated, c_init, K_l3, "standalone-probe-r0-migrated"
    )
    require(
        abs(probe_r2_freeze[1] - 1.0) <= TOL and probe_r2_freeze[2] <= TOL,
        f"Standalone r=2 freeze probe failed: {probe_r2_freeze}",
    )
    require(
        probe_r1_horizon[2] > 0.5
        and probe_r1_horizon[0] < 0.9
        and probe_r1_horizon[1] < 0.9,
        f"Standalone r=1 horizon probe failed: {probe_r1_horizon}",
    )
    require(
        abs(probe_r0_core[0] - 1.0) <= TOL and probe_r0_core[2] <= TOL,
        f"Standalone r=0 core probe failed: {probe_r0_core}",
    )
    require(
        probe_r0_migrated[2] > 0.5
        and probe_r0_migrated[0] < 0.9
        and probe_r0_migrated[1] < 0.9,
        f"Scenario B core migration probe failed: {probe_r0_migrated}",
    )

    print("\n" + "=" * 78)
    print(
        "CHECK 3: 3-LAYER RADIAL [[5,1,3]] TREE (125 BOUNDARY CLOCKS, d=3 -> 9 -> 27)"
    )
    print("=" * 78)
    print(
        "  [3A] Full-Channel Choi Certificates (composed in Scenario A's boundary pattern):"
    )
    print(
        f"    {'Radial Channel':34s} | {'||J-J(U)||_F':>12} | {'S(Phi(N))':>10} | {'phase':>20}"
    )
    print(
        f"    {'r=2 Outer Rind vs I':34s} | {r2_freeze_res:>12.2e} | {r2_freeze_s_choi:>10.6f} | {'EXACT FREEZE (I)':>20}"
    )
    print(
        f"    {'r=1 Mid Active vs K_l2':34s} | {r1_tick_res:>12.2e} | {r1_tick_s_choi:>10.6f} | {'EXACT TICK (K_l2)':>20}"
    )
    print(
        f"    {'r=1 Mid Horizon (min vs I,K_l2)':34s} | {min(r1_hor_res_id, r1_hor_res_tick):>12.4f} | "
        f"{r1_hor_s_choi:>10.6f} | {'NONUNITARY HORIZON':>20}"
    )
    print(
        f"    {'r=0 Deep Core (Scen. A) vs K_l3':34s} | {r0_core_res:>12.2e} | {r0_core_s_choi:>10.6f} | {'EXACT TICK (K_l3)':>20}"
    )
    print(
        f"    {'r=0 Deep Core (Scen. B, 2 gaps)':34s} | {'non-unitary':>12} | {r0_mig_s_choi:>10.6f} | {'HORIZON IN CORE':>20}"
    )
    print(
        f"    r=1 Mid Horizon normalized Choi eigenvalues: {[round(float(x), 4) for x in r1_hor_evals]}"
    )

    print(
        "\n  [3B] Actual Encoded-Tree Wire Marginals vs. Standalone Pure-Input Probes:"
    )
    print(
        f"    {'Decoding Cut':38s} | {'||in-I/2||':>10} | {'S(tree_out)':>11} | "
        f"{'<c0|out|c0>':>11} | {'S(pure_probe)':>13}"
    )
    print(
        f"    {'r=2 Outer Freeze (pre r=1 recovery)':38s} | {outer_in_dev:>10.2e} | "
        f"{s_outer_tree:>11.6f} | {ov_outer_tree:>11.6f} | {probe_r2_freeze[2]:>13.6f}"
    )
    print(
        f"    {'r=1 Mid Horizon  (pre r=0 recovery)':38s} | {mid_in_dev:>10.2e} | "
        f"{s_mid_tree:>11.6f} | {ov_mid_tree:>11.6f} | {probe_r1_horizon[2]:>13.6f}"
    )
    print(
        f"    {'r=0 Deep Core    (full recovery)':38s} | {'pure |c0>':>10} | "
        f"{s_core_tree:>11.6f} | {probe_r0_core[1]:>11.6f} | {probe_r0_core[2]:>13.6f}"
    )
    print(
        "    -> Marginal counterexample verified: actual encoded-tree wire marginals are I/2 "
        "(S = ln 2 = 0.693147, overlap = 0.5) at both r=2 and r=1; channel Choi certificates "
        "(Table 3A) separate exact freeze from the non-unitary stretched horizon."
    )

    return {
        "channel_certs": {
            "r2_freeze_vs_I": (r2_freeze_res, r2_freeze_s_choi),
            "r1_tick_vs_Kl2": (r1_tick_res, r1_tick_s_choi),
            "r1_horizon_choi_evals": r1_hor_evals.tolist(),
            "r1_horizon_s_choi": r1_hor_s_choi,
            "r0_core_vs_Kl3": (r0_core_res, r0_core_s_choi),
            "r0_migrated_choi_evals": r0_mig_evals.tolist(),
            "r0_migrated_s_choi": r0_mig_s_choi,
        },
        "tree_marginal_cuts": {
            "r2_outer_freeze_pre_r1_recovery": {
                "input_dev_from_half_I": outer_in_dev,
                "output_entropy": s_outer_tree,
                "output_overlap_c_init": ov_outer_tree,
            },
            "r1_mid_horizon_pre_r0_recovery": {
                "input_dev_from_half_I": mid_in_dev,
                "output_entropy": s_mid_tree,
                "output_overlap_c_init": ov_mid_tree,
            },
            "r0_core_full_recovery": {
                "output_entropy": s_core_tree,
                "output_fidelity_evolved": f_core_tree_ev,
            },
        },
        "pure_input_probes": {
            "r2_freeze": probe_r2_freeze,
            "r1_horizon": probe_r1_horizon,
            "r0_core": probe_r0_core,
            "r0_migrated": probe_r0_migrated,
        },
    }


def verify_2layer_pattern(
    pat: tuple[int, ...],
    expected: str,
    channel_fn: ChannelFn | None = None,
) -> tuple[float, float, float]:
    """Contract and assert a single 2-layer 25-clock [[5,1,3]] freeze pattern."""
    V5, kraus5, K_gate = build_happy_513_code()
    I2 = np.eye(2, dtype=complex)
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
    f_ev, f_0, s_core = evaluate_pure_probe(core_ch, c_init, K_l2, f"L2-eval-{pat}")
    if expected == "exact_core":
        assert_channel_matches_unitary(core_ch, K_l2, f"L2-{pat}")
        require(
            abs(f_ev - 1.0) <= TOL and s_core <= TOL,
            f"2-layer {pat}: expected exact core evolution, got F_ev={f_ev:.6f}, S={s_core:.6f}",
        )
    elif expected == "gap_core":
        assert_channel_nonunitary(core_ch, K_l2, f"L2-{pat}")
        require(
            s_core > 0.5 and f_ev < 0.9 and f_0 < 0.9,
            f"2-layer {pat}: expected stretched-horizon gap in core, got F_ev={f_ev:.6f}, F_0={f_0:.6f}, S={s_core:.6f}",
        )
    elif expected == "freeze_core":
        assert_channel_matches_unitary(core_ch, I2, f"L2-{pat}")
        require(
            abs(f_0 - 1.0) <= TOL and s_core <= TOL,
            f"2-layer {pat}: expected exact frame-0 core freeze, got F_0={f_0:.6f}, S={s_core:.6f}",
        )
    else:
        raise ValueError(f"Unknown expected phase: {expected}")
    return f_ev, f_0, s_core


def run_fault_detection_tests() -> None:
    print("\n" + "=" * 78)
    print("CHECK 4: MAINTAINED FAULT-DETECTION & DISCRIMINATING CONTROLS")
    print("=" * 78)

    V5, kraus5, K_gate = build_happy_513_code()
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    P5 = V5 @ V5.conj().T
    K_l1 = V5.conj().T @ kron_all([K_gate] * 5) @ V5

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
    #    yet MUST fail the production 2-layer exact-core channel/fidelity check!
    depol_ch: ChannelFn = lambda rho, kraus: (np.trace(rho) / 2.0) * P5
    contract_block_to_qubit_kraus(
        V5, kraus5, make_leaf_channel(1, K_gate), channel_fn=depol_ch, label="depol-L1"
    )
    depol_msg = ""
    try:
        verify_2layer_pattern((1, 1, 1, 1, 1), "exact_core", channel_fn=depol_ch)
    except AssertionError as exc:
        depol_msg = str(exc)
    require(
        bool(depol_msg),
        "Depolarizing CPTP control was not caught by production 2-layer check",
    )
    print(
        f"  [PASS] Valid-CPTP wrong-dynamics channel rejected by 2-layer check: {depol_msg}"
    )

    # 4. Depolarizing discriminating control: qubit depolarizing channel D(sigma) = Tr(sigma) I/2
    #    preserves the tree marginal I/2 identically, yet MUST fail coherent-freeze (I)
    #    and coherent-tick (K_l1) full-channel certificates!
    depol_qubit_kraus = [0.5 * P for P in (I2, X, Y, Z)]
    rho_depol_half = apply_kraus(0.5 * I2, depol_qubit_kraus)
    depol_marg_dev = float(np.linalg.norm(rho_depol_half - 0.5 * I2))
    require(
        depol_marg_dev <= TOL
        and abs(von_neumann_entropy(rho_depol_half) - math.log(2)) <= TOL,
        "Depolarizing qubit control failed to preserve I/2 marginal",
    )
    freeze_reject_msg = ""
    try:
        assert_channel_matches_unitary(depol_qubit_kraus, I2, "depol-vs-freeze")
    except AssertionError as exc:
        freeze_reject_msg = str(exc)
    require(
        "Choi unitary residual" in freeze_reject_msg,
        f"Coherent-freeze certificate failed to reject I/2-preserving depolarizer: {freeze_reject_msg!r}",
    )
    tick_reject_msg = ""
    try:
        assert_channel_matches_unitary(depol_qubit_kraus, K_l1, "depol-vs-tick")
    except AssertionError as exc:
        tick_reject_msg = str(exc)
    require(
        "Choi unitary residual" in tick_reject_msg,
        f"Coherent-tick certificate failed to reject I/2-preserving depolarizer: {tick_reject_msg!r}",
    )
    print(
        f"  [PASS] Depolarizing control: depolarizing channel preserves I/2 (dev={depol_marg_dev:.2e}, S=ln 2) "
        f"yet fails both coherent freeze ({freeze_reject_msg}) and tick ({tick_reject_msg})"
    )


def main() -> None:
    verify_hierarchical_vs_dense()
    run_2layer_radial_happy()
    run_3layer_radial_happy()
    run_fault_detection_tests()


if __name__ == "__main__":
    main()
