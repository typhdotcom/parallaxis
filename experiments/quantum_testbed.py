#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy",
# ]
# ///
"""Quantum-physics falsification testbed for the four `parallaxis` regimes.

Runs numerical checks with explicit state-validity and outcome tolerances across
four finite-dimensional quantum models:

1. Holographic QEC under boundary clock freezing and skew:
   - 3-qutrit Almheiri-Dong-Harlow (ADH) code (dim = 27): separates known-erasure
     reference decoupling (ADH eq. 19) from unknown-location Knill-Laflamme checks,
     and validates against an unrecoverable negative-control encoder.
   - [[5,1,3]] HaPPY pentagon stabilizer code (dim = 32): unknown-location recovery,
     frame-0 freeze, intermediate decoherence gap, Haar-random rogue clock, and
     multi-step staggered skew; plus 3-qubit repetition continuous-angle Zeno sweep.

2. Mutually-gated Page-Wootters / Wheeler-DeWitt closed universe:
   - One-way baseline, closed mutual deadlock vs. live seed, coherent superpositions,
     tunneling perturbation, and history-state reduced entropy.

3. Two-clock quantum vacuum ignition:
   - Model 3A: 4-qubit unitary Transverse-Field Ising vacuum (warp invariance,
     t=0 vs. t=3 slip ignition).
   - Model 3B: 3-level causal-record CPTP vacuum (strict first-tick exclusivity).

4. Horizon chain flip-density & 4-qubit cut entanglement vs. local observables:
   - Dynamical flip-density and Markov-1 conditional entropy on binary chains.
   - 4-qubit cut entanglement S(rho_A), one-body marginal deviation max_i ||rho_i - I/2||,
     and the named two-body interaction energy <H_int> for H_int = -Z0 Z1 - Z2 Z3
     reported separately (with a negative control rejecting blanket local-energy invariance).

5. Fault-detection self-tests:
   - Verifies that zero-output and trace-preserving identity-channel mutations fail
     their respective state-validity and intended-dynamics checks.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from itertools import product

import numpy as np

TOL = 1e-10
ChannelFn = Callable[[np.ndarray, list[np.ndarray]], np.ndarray]


# ---------------------------------------------------------------------------
# Verification and linear-algebra helpers
# ---------------------------------------------------------------------------


def require(condition: bool, message: str) -> None:
    """Enforce a verification check unconditionally (unaffected by python -O)."""
    if not condition:
        raise AssertionError(message)


def assert_valid_density_matrix(rho: np.ndarray, label: str, tol: float = TOL) -> None:
    """Verify that `rho` is Hermitian, unit-trace, and positive semidefinite."""
    require(
        rho.ndim == 2 and rho.shape[0] == rho.shape[1],
        f"{label}: expected square matrix, got shape {rho.shape}",
    )
    require(bool(np.all(np.isfinite(rho))), f"{label}: non-finite matrix entries")
    herm_err = float(np.linalg.norm(rho - rho.conj().T))
    require(
        herm_err <= tol, f"{label}: non-Hermitian (||rho - rho^dag|| = {herm_err:.3e})"
    )
    tr_val = complex(np.trace(rho))
    require(
        abs(tr_val - 1.0) <= tol,
        f"{label}: invalid trace Tr(rho) = {tr_val} (expected 1 +/- {tol:.1e})",
    )
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    min_eig = float(evals[0])
    require(
        min_eig >= -tol,
        f"{label}: not positive semidefinite (min eigenvalue = {min_eig:.3e})",
    )


def expm_hermitian(H: np.ndarray, coeff: complex = 1.0) -> np.ndarray:
    """Compute exp(coeff * H) exactly via eigendecomposition of Hermitian H."""
    H_sym = 0.5 * (H + H.conj().T)
    evals, evecs = np.linalg.eigh(H_sym)
    return (evecs * np.exp(coeff * evals)) @ evecs.conj().T


def kron_all(ops: list[np.ndarray]) -> np.ndarray:
    out = ops[0]
    for op in ops[1:]:
        out = np.kron(out, op)
    return out


def ket_fidelity(psi: np.ndarray, phi: np.ndarray) -> float:
    return float(abs(np.vdot(psi, phi)) ** 2)


def rho_fidelity_pure(rho: np.ndarray, psi: np.ndarray) -> float:
    return float(np.real(np.vdot(psi, rho @ psi)))


def von_neumann_entropy(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-12]
    return float(-np.sum(evals * np.log(evals)))


def partial_trace(rho: np.ndarray, dims: list[int], keep: list[int]) -> np.ndarray:
    n = len(dims)
    trace_out = [i for i in range(n) if i not in keep]
    reshaped = rho.reshape(dims + dims)
    # Trace from highest index down so axis indices stay valid.
    cur_n = n
    for idx in sorted(trace_out, reverse=True):
        reshaped = np.trace(reshaped, axis1=idx, axis2=idx + cur_n)
        cur_n -= 1
    keep_dim = int(np.prod([dims[i] for i in keep]))
    return reshaped.reshape((keep_dim, keep_dim))


def apply_kraus(rho: np.ndarray, kraus: list[np.ndarray]) -> np.ndarray:
    out = np.zeros_like(rho)
    for K in kraus:
        out += K @ rho @ K.conj().T
    return out


# ---------------------------------------------------------------------------
# TESTBED 1: Dynamic Boundary-Clocked Holographic QEC (Bet #3)
# ---------------------------------------------------------------------------


def build_adh_qutrit_code() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Build the 3-qutrit Almheiri-Dong-Harlow (ADH) holographic isometry.

    Returns:
      V: (27, 3) isometry encoding 1 bulk qutrit into 3 boundary qutrits.
      X3: single-qutrit Weyl shift operator (X3|j> = |(j+1) mod 3>).
      Z3: single-qutrit Weyl phase operator (Z3|j> = w^j |j>).
    """
    basis_triples = [
        [(0, 0, 0), (1, 1, 1), (2, 2, 2)],
        [(0, 1, 2), (1, 2, 0), (2, 0, 1)],
        [(0, 2, 1), (1, 0, 2), (2, 1, 0)],
    ]
    V = np.zeros((27, 3), dtype=complex)
    for logical_idx, triples in enumerate(basis_triples):
        for a, b, c in triples:
            V[9 * a + 3 * b + c, logical_idx] = 1.0 / math.sqrt(3.0)

    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    w = np.exp(2j * math.pi / 3.0)
    Z3 = np.diag([1.0, w, w**2])

    iso_err = float(np.linalg.norm(V.conj().T @ V - np.eye(3)))
    require(iso_err <= TOL, f"ADH encoder is not isometric (err={iso_err:.3e})")
    return V, X3, Z3


def check_unknown_single_site_kl(
    V: np.ndarray, X3: np.ndarray, Z3: np.ndarray, tol: float = TOL
) -> bool:
    """Check the Knill-Laflamme condition for unknown-location 1-qutrit errors."""
    I3 = np.eye(3, dtype=complex)
    paulis = [
        np.linalg.matrix_power(X3, p) @ np.linalg.matrix_power(Z3, q)
        for p in range(3)
        for q in range(3)
    ]
    for s1 in range(3):
        for s2 in range(3):
            for p1 in paulis[1:]:
                for p2 in paulis[1:]:
                    ops1 = [I3, I3, I3]
                    ops1[s1] = p1
                    ops2 = [I3, I3, I3]
                    ops2[s2] = p2
                    M = V.conj().T @ kron_all(ops1).conj().T @ kron_all(ops2) @ V
                    c = np.trace(M) / 3.0
                    if np.linalg.norm(M - c * I3) > tol:
                        return False
    return True


def erasure_decoupling_residual(
    V: np.ndarray, erased_site: int, boundary_dims: list[int]
) -> float:
    """Compute reference-decoupling residual ||rho_RE - rho_R (x) rho_E||_F.

    Encodes half of a maximally entangled reference-logical state |Phi+>_{RL}
    via (I_R (x) V) and measures decoupling of reference R from the erased
    boundary site E (ADH section 3.2, eq. 19). Vanishes iff erasure of site E
    is exactly recoverable from the complementary boundary sites.
    """
    d_log = V.shape[1]
    require(
        V.shape[0] == int(np.prod(boundary_dims)),
        f"Encoder output dim {V.shape[0]} != product(boundary_dims) {boundary_dims}",
    )
    require(
        0 <= erased_site < len(boundary_dims),
        f"Invalid erased_site {erased_site} for {len(boundary_dims)} boundary sites",
    )
    phi_plus = np.zeros(d_log * d_log, dtype=complex)
    for i in range(d_log):
        phi_plus[i * d_log + i] = 1.0 / math.sqrt(d_log)

    psi_full = np.kron(np.eye(d_log, dtype=complex), V) @ phi_plus
    rho_full = np.outer(psi_full, psi_full.conj())
    assert_valid_density_matrix(rho_full, f"decoupling full state (E={erased_site})")

    dims_full = [d_log] + boundary_dims
    rho_re = partial_trace(rho_full, dims_full, [0, 1 + erased_site])
    rho_r = partial_trace(rho_re, [d_log, boundary_dims[erased_site]], [0])
    rho_e = partial_trace(rho_re, [d_log, boundary_dims[erased_site]], [1])
    assert_valid_density_matrix(rho_re, f"rho_RE (E={erased_site})")
    assert_valid_density_matrix(rho_r, f"rho_R (E={erased_site})")
    assert_valid_density_matrix(rho_e, f"rho_E (E={erased_site})")
    return float(np.linalg.norm(rho_re - np.kron(rho_r, rho_e)))


def build_unrecoverable_adh_control(X3: np.ndarray, Z3: np.ndarray) -> np.ndarray:
    """Negative-control 3-qutrit encoder that stores all logical data on site 2.

    Uses the exact transversal factors u0 = Z3, u1 = X3 Z3, u2 = X3^2 Z3 so it
    passes isometry, full-product logical-X, and active-pair reduced-state
    invariance, while losing all logical information when site 2 is erased.
    """
    u1 = X3 @ Z3
    u2 = (X3 @ X3) @ Z3
    a = np.array([1.0, 0.0, 0.0], dtype=complex)
    evals, evecs = np.linalg.eig(u1)
    idx_one = int(np.argmin(np.abs(evals - 1.0)))
    b = evecs[:, idx_one]
    b = b / np.linalg.norm(b)
    require(
        float(np.linalg.norm(u1 @ b - b)) <= TOL,
        "Failed to construct +1 eigenvector of X3 @ Z3",
    )
    B = np.column_stack([a, u2 @ a, u2 @ (u2 @ a)])
    require(
        float(np.linalg.norm(B.conj().T @ B - np.eye(3))) <= TOL,
        "Negative-control third-site basis B is not orthonormal",
    )
    V_bad = np.column_stack([kron_all([a, b, B[:, i]]) for i in range(3)])
    iso_err = float(np.linalg.norm(V_bad.conj().T @ V_bad - np.eye(3)))
    require(
        iso_err <= TOL, f"Negative-control encoder not isometric (err={iso_err:.3e})"
    )
    return V_bad


def build_happy_513_code() -> tuple[
    np.ndarray, list[np.ndarray], np.ndarray, np.ndarray
]:
    r"""Build the [[5,1,3]] HaPPY holographic pentagon stabilizer code (dim = 32).

    Stabilizers: XZZXI, IXZZX, XIXZZ, ZXIXZ.
    Logical operators: X_L = XXXXX, Z_L = ZZZZZ, K_L = K^{\otimes 5} (K = S H).
    Distance d = 3: corrects any unknown-location 1-qubit error (t = 1).
    """
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    P_map = {"I": I2, "X": X, "Y": Y, "Z": Z}

    def pauli_str(s: str) -> np.ndarray:
        return kron_all([P_map[ch] for ch in s])

    gens = [pauli_str(s) for s in ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]]
    P_code = np.eye(32, dtype=complex)
    for g in gens:
        P_code = P_code @ (0.5 * (np.eye(32, dtype=complex) + g))

    Z_L = pauli_str("ZZZZZ")
    X_L = pauli_str("XXXXX")

    P_0 = P_code @ (0.5 * (np.eye(32, dtype=complex) + Z_L))
    evals, evecs = np.linalg.eigh(P_0)
    ket0_L = evecs[:, np.argmax(evals)]
    ket0_L = ket0_L / np.linalg.norm(ket0_L)
    ket1_L = X_L @ ket0_L
    V = np.column_stack([ket0_L, ket1_L])

    errors: list[np.ndarray] = [np.eye(32, dtype=complex)]
    for site in range(5):
        for p in (X, Y, Z):
            ops = [I2] * 5
            ops[site] = p
            errors.append(kron_all(ops))

    kraus_rec: list[np.ndarray] = []
    completeness = np.zeros((32, 32), dtype=complex)
    for E in errors:
        K = P_code @ E.conj().T
        kraus_rec.append(K)
        completeness += K.conj().T @ K
    require(
        float(np.linalg.norm(completeness - np.eye(32))) <= TOL,
        "[[5,1,3]] recovery channel is not trace-preserving",
    )

    return V, kraus_rec, X_L, Z_L


def build_repetition_3_code() -> tuple[np.ndarray, list[np.ndarray]]:
    """3-qubit bit-flip code (|0_L>=|000>, |1_L>=|111>, X_L = XXX)."""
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
    comp = sum(K.conj().T @ K for K in kraus_rec)
    require(
        float(np.linalg.norm(comp - np.eye(8))) <= TOL,
        "3-qubit repetition recovery channel is not trace-preserving",
    )
    return V, kraus_rec


def check_happy_one_rogue_recovery(
    channel_fn: ChannelFn | None = None,
    seed: int = 42,
    tol: float = TOL,
) -> float:
    """Verify state validity and fidelity for 1 Haar-random rogue clock on [[5,1,3]]."""
    fn = apply_kraus if channel_fn is None else channel_fn
    V5, kraus5, _, _ = build_happy_513_code()
    H = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    S = np.diag([1.0, 1j])
    K_gate = S @ H
    K_all = kron_all([K_gate] * 5)

    c_bulk = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_bulk /= np.linalg.norm(c_bulk)
    psi5_0 = V5 @ c_bulk
    psi5_1 = K_all @ psi5_0

    rng = np.random.default_rng(seed)
    M = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    Q, R = np.linalg.qr(M)
    R_rogue = Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))

    psi_1rogue = kron_all([R_rogue, K_gate, K_gate, K_gate, K_gate]) @ psi5_0
    rho_1rogue = fn(np.outer(psi_1rogue, psi_1rogue.conj()), kraus5)
    assert_valid_density_matrix(
        rho_1rogue, "[[5,1,3]] 1-rogue recovered state", tol=tol
    )
    f_ev = rho_fidelity_pure(rho_1rogue, psi5_1)
    require(
        abs(f_ev - 1.0) <= tol,
        f"[[5,1,3]] 1-rogue recovery failed: F(evolved) = {f_ev:.10f} (expected 1.0)",
    )
    return f_ev


def run_testbed_1(channel_fn: ChannelFn | None = None) -> dict[str, object]:
    fn = apply_kraus if channel_fn is None else channel_fn
    print("=" * 78)
    print("TESTBED 1: DYNAMIC BOUNDARY-CLOCKED HOLOGRAPHIC QEC (BET #3)")
    print("=" * 78)

    # 1A: 3-qutrit ADH code — separate unknown-location KL check from known-erasure decoupling
    V_adh, X3, Z3 = build_adh_qutrit_code()
    kl_unknown_ok = check_unknown_single_site_kl(V_adh, X3, Z3)
    require(
        not kl_unknown_ok,
        "Expected ADH [[3,1,2]]_3 to fail unknown-location 1-site Knill-Laflamme",
    )

    adh_decoupling = [
        erasure_decoupling_residual(V_adh, erased_site=site, boundary_dims=[3, 3, 3])
        for site in range(3)
    ]
    for site, res in enumerate(adh_decoupling):
        require(
            res <= TOL,
            f"ADH reference-decoupling failed on erased site {site}: residual={res:.3e}",
        )

    # Known-erasure reduced-state matches (secondary consistency check)
    I3 = np.eye(3, dtype=complex)
    u0, u1, u2 = Z3, X3 @ Z3, (X3 @ X3) @ Z3
    psi_bulk = np.array([1.0, 1j, -0.5], dtype=complex)
    psi_bulk /= np.linalg.norm(psi_bulk)
    psi_0 = V_adh @ psi_bulk
    psi_evolved = V_adh @ (X3 @ psi_bulk)
    require(
        ket_fidelity(kron_all([u0, u1, u2]) @ psi_0, psi_evolved) >= 1.0 - TOL,
        "ADH transversal product u0 (x) u1 (x) u2 failed to implement logical X3",
    )

    rho_1frozen = np.outer(
        kron_all([u0, u1, I3]) @ psi_0, (kron_all([u0, u1, I3]) @ psi_0).conj()
    )
    rho_target = np.outer(psi_evolved, psi_evolved.conj())
    rho_0 = np.outer(psi_0, psi_0.conj())
    rdm_1frozen = partial_trace(rho_1frozen, [3, 3, 3], [0, 1])
    rdm_target = partial_trace(rho_target, [3, 3, 3], [0, 1])
    adh_active_match = float(np.linalg.norm(rdm_1frozen - rdm_target))
    require(
        adh_active_match <= TOL, f"ADH active-pair match failed: {adh_active_match:.3e}"
    )

    rho_2frozen = np.outer(
        kron_all([u0, I3, I3]) @ psi_0, (kron_all([u0, I3, I3]) @ psi_0).conj()
    )
    rdm_2frozen = partial_trace(rho_2frozen, [3, 3, 3], [1, 2])
    rdm_frame0 = partial_trace(rho_0, [3, 3, 3], [1, 2])
    adh_frozen_match = float(np.linalg.norm(rdm_2frozen - rdm_frame0))
    require(
        adh_frozen_match <= TOL, f"ADH frozen-pair match failed: {adh_frozen_match:.3e}"
    )

    # Maintained unrecoverable negative control: unrecoverable encoder using the same u0, u1, u2
    V_bad = build_unrecoverable_adh_control(X3, Z3)
    bad_logical_err = float(np.linalg.norm(kron_all([u0, u1, u2]) @ V_bad - V_bad @ X3))
    require(
        bad_logical_err <= TOL,
        f"Negative-control logical-X residual unexpectedly large: {bad_logical_err:.3e}",
    )
    psi_bad_0 = V_bad @ psi_bulk
    psi_bad_ev = V_bad @ (X3 @ psi_bulk)
    rho_bad_1frozen = np.outer(
        kron_all([u0, u1, I3]) @ psi_bad_0, (kron_all([u0, u1, I3]) @ psi_bad_0).conj()
    )
    rho_bad_target = np.outer(psi_bad_ev, psi_bad_ev.conj())
    bad_active_match = float(
        np.linalg.norm(
            partial_trace(rho_bad_1frozen, [3, 3, 3], [0, 1])
            - partial_trace(rho_bad_target, [3, 3, 3], [0, 1])
        )
    )
    require(
        bad_active_match <= TOL,
        f"Negative control unexpectedly failed active-pair match: {bad_active_match:.3e}",
    )
    # Confirm orthogonal logical inputs |0>, |1> are indistinguishable on active pair {0,1}
    rho_bad_l0 = np.outer(V_bad[:, 0], V_bad[:, 0].conj())
    rho_bad_l1 = np.outer(V_bad[:, 1], V_bad[:, 1].conj())
    bad_logical_sep = float(
        np.linalg.norm(
            partial_trace(rho_bad_l0, [3, 3, 3], [0, 1])
            - partial_trace(rho_bad_l1, [3, 3, 3], [0, 1])
        )
    )
    require(
        bad_logical_sep <= TOL,
        f"Negative control leaked logical info to active pair: {bad_logical_sep:.3e}",
    )
    bad_decoupling_e2 = erasure_decoupling_residual(
        V_bad, erased_site=2, boundary_dims=[3, 3, 3]
    )
    require(
        bad_decoupling_e2 > 0.5,
        f"Reference decoupling failed to reject unrecoverable encoder: {bad_decoupling_e2:.3e}",
    )

    print(
        f"[ADH 3-qutrit code] Unknown-location 1-site KL passed? {kl_unknown_ok} (asserted False)"
    )
    print(
        "  -> Known-erasure reference decoupling ||rho_RE - rho_R (x) rho_E||_F "
        f"(E=0,1,2): {[round(x, 16) for x in adh_decoupling]} (all <= {TOL:.0e}, PASS)"
    )
    print(
        f"  -> Secondary reduced-state matches: active-pair ||drho|| = {adh_active_match:.2e}, "
        f"frozen-pair ||drho|| = {adh_frozen_match:.2e}"
    )
    print(
        "  -> Unrecoverable negative control (site-2 encoder, same u0,u1,u2): "
        f"active-pair match = {bad_active_match:.2e}, logical-0/1 active-pair diff = {bad_logical_sep:.2e}, "
        f"decoupling(E=2) = {bad_decoupling_e2:.6f} (REJECTED as unrecoverable)"
    )

    # 1B: [[5,1,3]] HaPPY Pentagon Code — unknown-location syndrome recovery
    V5, kraus5, X_L, _ = build_happy_513_code()
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    H = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    S = np.diag([1.0, 1j])
    K_gate = S @ H
    K_all = kron_all([K_gate] * 5)

    P5 = V5 @ V5.conj().T
    require(
        float(np.linalg.norm(K_all @ P5 @ K_all.conj().T - P5)) <= TOL,
        "K^{\\otimes 5} does not preserve [[5,1,3]] code space",
    )
    K_logical = V5.conj().T @ K_all @ V5
    require(
        float(np.linalg.norm(K_logical @ K_logical.conj().T - I2)) <= TOL,
        "Induced logical K on [[5,1,3]] is not unitary",
    )

    c_bulk = np.array([1.0, 0.6 + 0.8j], dtype=complex)
    c_bulk /= np.linalg.norm(c_bulk)
    psi5_0 = V5 @ c_bulk
    psi5_1 = K_all @ psi5_0
    psi5_X = X_L @ psi5_0

    print("\n[[[5,1,3]] HaPPY Pentagon Code — Unknown-Location Syndrome Recovery]")
    print(
        "  (a) Discrete transversal Pauli tick X_L = X^{\\otimes 5}, k frozen clocks:"
    )
    print(
        f"      {'k_frozen':>8} | {'F(evolved)':>11} | {'F(frame 0)':>11} | {'Tr(rho_rec)':>11} | {'check':>12}"
    )
    pauli_rows: list[tuple[int, float, float]] = []
    for k_frozen in range(6):
        ops = [I2 if j < k_frozen else X for j in range(5)]
        psi_raw = kron_all(ops) @ psi5_0
        rho_rec = fn(np.outer(psi_raw, psi_raw.conj()), kraus5)
        assert_valid_density_matrix(rho_rec, f"[[5,1,3]] Pauli k_frozen={k_frozen}")
        f_ev = rho_fidelity_pure(rho_rec, psi5_X)
        f_0 = rho_fidelity_pure(rho_rec, psi5_0)
        pauli_rows.append((k_frozen, f_ev, f_0))
        if k_frozen in (0, 1):
            require(
                abs(f_ev - 1.0) <= TOL,
                f"[[5,1,3]] Pauli k={k_frozen}: expected F(evolved)=1, got {f_ev:.6f}",
            )
            tag = "assert F_ev=1"
        elif k_frozen in (4, 5):
            require(
                abs(f_0 - 1.0) <= TOL,
                f"[[5,1,3]] Pauli k={k_frozen}: expected F(frame0)=1, got {f_0:.6f}",
            )
            tag = "assert F_0=1"
        else:
            require(
                f_ev < 0.9 and f_0 < 0.9,
                f"[[5,1,3]] Pauli gap k={k_frozen}: expected degradation, got ({f_ev:.6f}, {f_0:.6f})",
            )
            tag = "assert gap"
        print(
            f"      {k_frozen:>8d} | {f_ev:>11.6f} | {f_0:>11.6f} | {np.real(np.trace(rho_rec)):>11.6f} | {tag:>12}"
        )

    print(
        "\n  (b) Discrete transversal Clifford tick K_L = (SH)^{\\otimes 5}, k frozen clocks:"
    )
    print(
        f"      {'k_frozen':>8} | {'F(evolved)':>11} | {'F(frame 0)':>11} | {'S_vN(bulk)':>11} | {'check':>14}"
    )
    clifford_rows: list[tuple[int, float, float, float]] = []
    for k_frozen in range(6):
        ops = [I2 if j < k_frozen else K_gate for j in range(5)]
        psi_raw = kron_all(ops) @ psi5_0
        rho_rec = fn(np.outer(psi_raw, psi_raw.conj()), kraus5)
        assert_valid_density_matrix(rho_rec, f"[[5,1,3]] Clifford k_frozen={k_frozen}")
        rho_bulk = V5.conj().T @ rho_rec @ V5
        assert_valid_density_matrix(rho_bulk, f"[[5,1,3]] Clifford bulk k={k_frozen}")
        f_ev = rho_fidelity_pure(rho_rec, psi5_1)
        f_0 = rho_fidelity_pure(rho_rec, psi5_0)
        s_bulk = von_neumann_entropy(rho_bulk)
        clifford_rows.append((k_frozen, f_ev, f_0, s_bulk))
        if k_frozen in (0, 1):
            require(
                abs(f_ev - 1.0) <= TOL and s_bulk <= TOL,
                f"[[5,1,3]] Clifford k={k_frozen}: expected exact recovery, got F={f_ev:.6f}, S={s_bulk:.6f}",
            )
            tag = "assert exact"
        elif k_frozen in (4, 5):
            require(
                abs(f_0 - 1.0) <= TOL and s_bulk <= TOL,
                f"[[5,1,3]] Clifford k={k_frozen}: expected frame-0 freeze, got F0={f_0:.6f}, S={s_bulk:.6f}",
            )
            tag = "assert freeze"
        else:
            require(
                s_bulk > 0.5 and f_ev < 0.9 and f_0 < 0.9,
                f"[[5,1,3]] Clifford gap k={k_frozen}: expected mixed bulk, got F={f_ev:.6f}, F0={f_0:.6f}, S={s_bulk:.6f}",
            )
            tag = "assert mixed"
        print(
            f"      {k_frozen:>8d} | {f_ev:>11.6f} | {f_0:>11.6f} | {s_bulk:>11.6f} | {tag:>14}"
        )

    # (c) 1 arbitrary Haar-random rogue clock
    f_1rogue = check_happy_one_rogue_recovery(channel_fn=fn)
    print(
        f"\n  (c) 1 arbitrary Haar-random rogue clock on [[5,1,3]]: "
        f"F(evolved) = {f_1rogue:.10f} (asserted 1.0 +/- {TOL:.0e}, PASS)"
    )

    # (c2) Multi-step staggered boundary skew
    stagger = [0, 1, 0, 1]
    print(
        "\n  (c2) Multi-step staggered boundary skew ([0,1,0,1] vs honest [1,1,1,1]) on [[5,1,3]]:"
    )
    skew_results: dict[int, list[float]] = {}
    for k_skew in (1, 2):
        rho_cur = np.outer(psi5_0, psi5_0.conj())
        fids = []
        for step, s_bit in enumerate(stagger, start=1):
            ops = [K_gate if (j >= k_skew or s_bit) else I2 for j in range(5)]
            U_s = kron_all(ops)
            rho_cur = fn(U_s @ rho_cur @ U_s.conj().T, kraus5)
            assert_valid_density_matrix(
                rho_cur, f"[[5,1,3]] staggered k_skew={k_skew} step={step}"
            )
            target = np.linalg.matrix_power(K_all, step) @ psi5_0
            fids.append(rho_fidelity_pure(rho_cur, target))
        skew_results[k_skew] = fids
        if k_skew == 1:
            for step, fid in enumerate(fids, start=1):
                require(
                    abs(fid - 1.0) <= TOL,
                    f"[[5,1,3]] staggered k_skew=1 step={step}: expected 1.0, got {fid:.6f}",
                )
            tag = "PASS (exact)"
        else:
            require(
                min(fids) < 0.9,
                f"[[5,1,3]] staggered k_skew=2: expected degradation, got {fids}",
            )
            tag = "PASS (degraded)"
        print(
            f"       k_skew={k_skew} (t=1): F(ideal bulk step 1..4) = {[round(x, 6) for x in fids]} [{tag}]"
        )

    # Only print summary after every [[5,1,3]] assertion above succeeded.
    print("  -> VERIFIED [[5,1,3]] 3-phase outcome (n=5, d=3, t=1):")
    print("     k<=1 frozen/rogue/skewed -> exact recovery (F=1);")
    print("     k in {2,3} -> mixed/corrupted intermediate gap;")
    print("     k>=4 frozen -> exact frame-0 freeze (F_0=1).")

    # 1C: Continuous gate angle on 3-qubit repetition code
    V3, kraus3 = build_repetition_3_code()
    psi3_0 = V3 @ c_bulk
    psi3_X = kron_all([X, X, X]) @ psi3_0
    print(
        "\n  (d) Continuous gate angle u(theta) = exp(-i * theta/2 * X) on 3-qubit code (0 frozen):"
    )
    print(
        f"      {'theta/pi':>8} | {'F(evolved)':>11} | {'F(frame 0)':>11} | {'S_vN(bulk)':>11} | {'role':>12}"
    )
    angle_rows: dict[float, tuple[float, float, float]] = {}
    for frac in [0.0, 0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9, 1.0]:
        theta = frac * math.pi
        u = expm_hermitian(X, -0.5j * theta)
        psi_raw = kron_all([u, u, u]) @ psi3_0
        rho_rec = fn(np.outer(psi_raw, psi_raw.conj()), kraus3)
        assert_valid_density_matrix(rho_rec, f"3-qubit rep angle={frac}pi")
        rho_b = V3.conj().T @ rho_rec @ V3
        assert_valid_density_matrix(rho_b, f"3-qubit rep bulk angle={frac}pi")
        f_ev = rho_fidelity_pure(rho_rec, psi3_X)
        f_0 = rho_fidelity_pure(rho_rec, psi3_0)
        s_b = von_neumann_entropy(rho_b)
        angle_rows[frac] = (f_ev, f_0, s_b)
        if frac == 0.0:
            require(
                abs(f_0 - 1.0) <= TOL, f"3-qubit angle=0: expected F_0=1, got {f_0}"
            )
            role = "assert F_0=1"
        elif frac == 0.1:
            require(
                f_0 > 0.99, f"3-qubit angle=0.1pi: expected Zeno F_0>0.99, got {f_0}"
            )
            role = "assert Zeno"
        elif frac == 0.5:
            require(s_b > 0.3, f"3-qubit angle=0.5pi: expected mixed S>0.3, got {s_b}")
            role = "assert mixed"
        elif frac == 1.0:
            require(
                abs(f_ev - 1.0) <= TOL, f"3-qubit angle=pi: expected F_ev=1, got {f_ev}"
            )
            role = "assert F_ev=1"
        else:
            role = "exploratory"
        print(
            f"      {frac:>8.2f} | {f_ev:>11.6f} | {f_0:>11.6f} | {s_b:>11.6f} | {role:>12}"
        )

    return {
        "adh_kl_unknown_ok": kl_unknown_ok,
        "adh_decoupling": adh_decoupling,
        "bad_decoupling_e2": bad_decoupling_e2,
        "happy_1rogue_f": f_1rogue,
        "happy_skew": skew_results,
        "pauli_rows": pauli_rows,
        "clifford_rows": clifford_rows,
        "angle_rows": angle_rows,
    }


# ---------------------------------------------------------------------------
# TESTBED 2: Mutually-Gated Page-Wootters Closed Universe (Bet #4)
# ---------------------------------------------------------------------------


def run_testbed_2() -> dict[str, object]:
    print("\n" + "=" * 78)
    print("TESTBED 2: MUTUALLY-GATED PAGE-WOOTTERS / WHEELER-DEWITT UNIVERSE (BET #4)")
    print("=" * 78)

    D = 8
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    P0 = np.array([[1, 0], [0, 0]], dtype=complex)
    P1 = np.array([[0, 0], [0, 1]], dtype=complex)

    U_sub = np.zeros((2 * D, 2 * D), dtype=complex)
    for t in range(D):
        t_next = (t + 1) % D
        gate_m = X if t in (0, D - 1) else I2
        for m_in in range(2):
            for m_out in range(2):
                U_sub[2 * t_next + m_out, 2 * t + m_in] = gate_m[m_out, m_in]
    require(
        float(np.linalg.norm(U_sub.conj().T @ U_sub - np.eye(2 * D))) <= TOL,
        "U_sub is not unitary",
    )

    I_sub = np.eye(2 * D, dtype=complex)
    P0_M = np.kron(np.eye(D, dtype=complex), P0)
    P1_M = np.kron(np.eye(D, dtype=complex), P1)

    U_B_gates_A = np.kron(I_sub, P0_M) + np.kron(U_sub, P1_M)
    U_A_gates_B = np.kron(P0_M, I_sub) + np.kron(P1_M, U_sub)
    require(
        float(np.linalg.norm(U_B_gates_A.conj().T @ U_B_gates_A - np.eye((2 * D) ** 2)))
        <= TOL,
        "U_B_gates_A is not unitary",
    )
    require(
        float(np.linalg.norm(U_A_gates_B.conj().T @ U_A_gates_B - np.eye((2 * D) ** 2)))
        <= TOL,
        "U_A_gates_B is not unitary",
    )

    T_op_1 = np.kron(np.diag(np.arange(D, dtype=float)), I2)
    T_A = np.kron(T_op_1, I_sub)
    T_B = np.kron(I_sub, T_op_1)

    def ket_cm(t: int, m: int) -> np.ndarray:
        v = np.zeros(2 * D, dtype=complex)
        v[2 * t + m] = 1.0
        return v

    # 2A: One-way clocking baseline
    U_oneway = U_A_gates_B @ np.kron(U_sub, I_sub)
    psi = np.kron(ket_cm(0, 0), ket_cm(0, 0))
    oneway_t: list[tuple[float, float]] = []
    for step in range(1, 7):
        psi = U_oneway @ psi
        ta = float(np.real(np.vdot(psi, T_A @ psi)))
        tb = float(np.real(np.vdot(psi, T_B @ psi)))
        require(
            abs(ta - step) <= TOL and abs(tb - step) <= TOL,
            f"One-way step {step}: expected ({step}, {step}), got ({ta}, {tb})",
        )
        oneway_t.append((ta, tb))
    print("[2A] One-way clocking (external -> A -> B) from |t=0,m=0; t=0,m=0>:")
    print(
        "     step 1..6 (<T_A>, <T_B>):",
        [(round(a, 2), round(b, 2)) for a, b in oneway_t],
        "[PASS]",
    )

    # 2B: Closed mutual clocking on deadlocked vs. live-seed superpositions
    U_mut = U_A_gates_B @ U_B_gates_A
    print(
        "\n[2B] Closed mutual clocking (no external anchor) from "
        "cos(theta)|dead: 0,0;0,0> + sin(theta)|live: 1,1;1,1>:"
    )
    print(
        f"     {'theta/pi':>8} | {'sin^2(th)':>9} | {'<dT_A>(n=5)':>11} | "
        f"{'<dT_B>(n=5)':>11} | {'P(deadlocked)':>13}"
    )
    psi_00 = np.kron(ket_cm(0, 0), ket_cm(0, 0))
    psi_11 = np.kron(ket_cm(1, 1), ket_cm(1, 1))
    P_zero_ticks = np.kron(
        np.kron(np.diag([1.0] + [0.0] * (D - 1)), I2),
        np.kron(np.diag([1.0] + [0.0] * (D - 1)), I2),
    )
    mutual_rows: list[tuple[float, float, float, float]] = []
    for frac in [0.0, 0.1, 0.25, 0.5]:
        th = frac * math.pi
        psi0 = math.cos(th) * psi_00 + math.sin(th) * psi_11
        ta0 = float(np.real(np.vdot(psi0, T_A @ psi0)))
        tb0 = float(np.real(np.vdot(psi0, T_B @ psi0)))
        psi = psi0.copy()
        for _ in range(5):
            psi = U_mut @ psi
        dta = float(np.real(np.vdot(psi, T_A @ psi))) - ta0
        dtb = float(np.real(np.vdot(psi, T_B @ psi))) - tb0
        pf = float(np.real(np.vdot(psi, P_zero_ticks @ psi)))
        expected_dt = 5.0 * (math.sin(th) ** 2)
        expected_pf = math.cos(th) ** 2
        require(
            abs(dta - expected_dt) <= TOL
            and abs(dtb - expected_dt) <= TOL
            and abs(pf - expected_pf) <= TOL,
            f"Closed mutual frac={frac}: expected dT={expected_dt:.6f}, P_dead={expected_pf:.6f}, "
            f"got ({dta:.6f}, {dtb:.6f}, {pf:.6f})",
        )
        mutual_rows.append((frac, dta, dtb, pf))
        print(
            f"     {frac:>8.2f} | {math.sin(th) ** 2:>9.4f} | {dta:>11.4f} | {dtb:>11.4f} | {pf:>13.4f}"
        )

    # 2C: Quantum tunneling perturbation breaking strict mutual gating
    X_M = np.kron(np.eye(D, dtype=complex), X)
    H_tun = np.kron(X_M, I_sub) + np.kron(I_sub, X_M)
    print(
        "\n[2C] Quantum tunneling U_tun(eps) = exp(-i*eps*(X_A+X_B)) added to mutual loop from |00>:"
    )
    print(
        f"     {'eps':>8} | {'<T_A>(n=5)':>10} | {'<T_B>(n=5)':>10} | {'P(still deadlocked)':>19} | {'role':>12}"
    )
    tunnel_pdead: dict[float, float] = {}
    for eps in [0.0, 0.02, 0.05, 0.1, 0.25, 0.5]:
        U_step = U_mut @ expm_hermitian(H_tun, -1j * eps)
        psi = psi_00.copy()
        for _ in range(5):
            psi = U_step @ psi
        ta = float(np.real(np.vdot(psi, T_A @ psi)))
        tb = float(np.real(np.vdot(psi, T_B @ psi)))
        pf = float(np.real(np.vdot(psi, P_zero_ticks @ psi)))
        tunnel_pdead[eps] = pf
        if eps == 0.0:
            require(
                abs(ta) <= TOL and abs(tb) <= TOL and abs(pf - 1.0) <= TOL,
                f"Tunneling eps=0.0 failed deadlock check: ({ta}, {tb}, {pf})",
            )
            role = "assert dead"
        elif eps == 0.5:
            require(
                ta > 1.0 and tb > 1.0 and pf < 0.2,
                f"Tunneling eps=0.5 failed escape check: ({ta}, {tb}, {pf})",
            )
            role = "assert escape"
        else:
            role = "exploratory"
        print(
            f"     {eps:>8.2f} | {ta:>10.4f} | {tb:>10.4f} | {pf:>19.6f} | {role:>12}"
        )
    require(
        tunnel_pdead[0.5] < tunnel_pdead[0.25] < tunnel_pdead[0.1] < tunnel_pdead[0.0],
        f"Tunneling deadlock probability did not decrease monotonically: {tunnel_pdead}",
    )

    # 2D: Explicit Feynman-Kitaev / Wheeler-DeWitt history Hamiltonian H_FK |Psi> = 0
    T_hist = 5
    dim_ab = (2 * D) ** 2
    I_ab = np.eye(dim_ab, dtype=complex)
    H_fk = np.zeros((T_hist * dim_ab, T_hist * dim_ab), dtype=complex)
    for n in range(T_hist - 1):
        s0, e0 = n * dim_ab, (n + 1) * dim_ab
        s1, e1 = (n + 1) * dim_ab, (n + 2) * dim_ab
        H_fk[s0:e0, s0:e0] += I_ab
        H_fk[s1:e1, s1:e1] += I_ab
        H_fk[s1:e1, s0:e0] -= U_mut
        H_fk[s0:e0, s1:e1] -= U_mut.conj().T
    require(
        float(np.linalg.norm(H_fk - H_fk.conj().T)) <= TOL,
        "Feynman-Kitaev H_FK is not Hermitian",
    )

    psi_hist_00 = [np.linalg.matrix_power(U_mut, n) @ psi_00 for n in range(T_hist)]
    psi_hist_11 = [np.linalg.matrix_power(U_mut, n) @ psi_11 for n in range(T_hist)]
    Psi_00 = np.concatenate(psi_hist_00) / math.sqrt(T_hist)
    Psi_11 = np.concatenate(psi_hist_11) / math.sqrt(T_hist)
    # Negative control: static non-history state |n> (x) |11> (fails to evolve under U_mut)
    Psi_bad = np.concatenate([psi_11 for _ in range(T_hist)]) / math.sqrt(T_hist)

    res_00 = float(np.linalg.norm(H_fk @ Psi_00))
    res_11 = float(np.linalg.norm(H_fk @ Psi_11))
    res_bad = float(np.linalg.norm(H_fk @ Psi_bad))
    require(res_00 <= TOL, f"H_FK |Psi_00> residual too large: {res_00:.3e}")
    require(res_11 <= TOL, f"H_FK |Psi_11> residual too large: {res_11:.3e}")
    require(
        res_bad > 0.5,
        f"H_FK failed to reject static non-history state |Psi_bad>: {res_bad:.3e}",
    )

    rho_sys_00 = sum(np.outer(p, p.conj()) for p in psi_hist_00) / T_hist
    rho_sys_11 = sum(np.outer(p, p.conj()) for p in psi_hist_11) / T_hist
    assert_valid_density_matrix(rho_sys_00, "WDW rho_sys_00")
    assert_valid_density_matrix(rho_sys_11, "WDW rho_sys_11")
    s_00 = von_neumann_entropy(rho_sys_00)
    s_11 = von_neumann_entropy(rho_sys_11)
    require(s_00 <= TOL, f"WDW |00> history entropy expected 0, got {s_00:.6f}")
    require(
        abs(s_11 - math.log(T_hist)) <= TOL,
        f"WDW |11> history entropy expected ln {T_hist}, got {s_11:.6f}",
    )
    print(
        f"\n[2D] Explicit Feynman-Kitaev constraint H_FK |Psi> = 0 (dim={T_hist * dim_ab}):"
    )
    print(
        f"     ||H_FK |Psi_00>|| = {res_00:.2e}, ||H_FK |Psi_11>|| = {res_11:.2e} "
        f"(asserted <= {TOL:.0e}); static non-history control ||H_FK |Psi_bad>|| = {res_bad:.4f} (REJECTED)"
    )
    print(
        f"     Reduced entropy S(rho_AB): |00> -> {s_00:.6f} (asserted 0), "
        f"|11> -> {s_11:.6f} (asserted ln {T_hist} = {math.log(T_hist):.6f}) [PASS]"
    )

    return {
        "oneway_t": oneway_t,
        "mutual_rows": mutual_rows,
        "tunnel_pdead": tunnel_pdead,
        "wdw_entropies": (s_00, s_11),
        "h_fk_residuals": (res_00, res_11, res_bad),
    }


# ---------------------------------------------------------------------------
# TESTBED 3: Two-Clock Quantum Vacuum Ignition (Bet #1)
# ---------------------------------------------------------------------------


def check_cptp_first_tick_ignition(
    channel_fn: ChannelFn | None = None, tol: float = TOL
) -> dict[str, list[float]]:
    """Run and verify the 3-level causal-record CPTP vacuum ignition checks."""
    fn = apply_kraus if channel_fn is None else channel_fn

    def ket3(i: int) -> np.ndarray:
        v = np.zeros(3, dtype=complex)
        v[i] = 1.0
        return v

    K_sync = [
        np.outer(ket3(1), ket3(0).conj()),
        np.outer(ket3(1), ket3(1).conj()),
        np.outer(ket3(2), ket3(2).conj()),
    ]
    K_asym = [
        np.outer(ket3(2), ket3(0).conj()),
        np.outer(ket3(1), ket3(1).conj()),
        np.outer(ket3(2), ket3(2).conj()),
    ]
    require(
        float(np.linalg.norm(sum(K.conj().T @ K for K in K_sync) - np.eye(3))) <= tol,
        "K_sync not trace-preserving",
    )
    require(
        float(np.linalg.norm(sum(K.conj().T @ K for K in K_asym) - np.eye(3))) <= tol,
        "K_asym not trace-preserving",
    )
    P_defect = np.outer(ket3(2), ket3(2).conj())

    N = 10
    full = [1] * N
    warped = [1, 0, 1, 0, 0, 1, 1, 0, 1, 0]
    skip0 = [0] + [1] * (N - 1)
    skip3 = [1, 1, 1, 0] + [1] * (N - 4)

    def run_cptp(W0: list[int], W1: list[int], label: str) -> list[float]:
        rho = np.outer(ket3(0), ket3(0).conj())
        out = []
        for step, (a, b) in enumerate(zip(W0, W1)):
            if a and b:
                rho = fn(rho, K_sync)
            elif a != b:
                rho = fn(rho, K_asym)
            assert_valid_density_matrix(
                rho, f"CPTP vacuum ({label}) step={step}", tol=tol
            )
            out.append(float(np.real(np.trace(P_defect @ rho))))
        return out

    cptp_traces = {
        "Sync fullClock": run_cptp(full, full, "sync-full"),
        "Sync arbitrary warp": run_cptp(warped, warped, "sync-warp"),
        "Desync ONLY at t=0": run_cptp(full, skip0, "desync-t0"),
        "Desync ONLY at t=3": run_cptp(full, skip3, "desync-t3"),
    }
    for label in ("Sync fullClock", "Sync arbitrary warp", "Desync ONLY at t=3"):
        require(
            max(abs(x) for x in cptp_traces[label]) <= tol,
            f"CPTP {label}: expected P(defect)=0, got {cptp_traces[label]}",
        )
    require(
        all(abs(x - 1.0) <= tol for x in cptp_traces["Desync ONLY at t=0"]),
        f"CPTP t=0 desync: expected P(defect)=1 persistently, got {cptp_traces['Desync ONLY at t=0']}",
    )
    return cptp_traces


def run_testbed_3(channel_fn: ChannelFn | None = None) -> dict[str, object]:
    print("\n" + "=" * 78)
    print(
        "TESTBED 3: TWO-CLOCK QUANTUM VACUUM IGNITION — UNITARY VS. CAUSAL-RECORD (BET #1)"
    )
    print("=" * 78)

    # Model 3A: 4-qubit Transverse-Field Ising chain (dim = 16)
    L = 4
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)

    H0 = np.zeros((2**L, 2**L), dtype=complex)
    H1 = np.zeros((2**L, 2**L), dtype=complex)
    g = 0.8
    for i in range(L):
        ops_zz = [I2] * L
        ops_zz[i] = Z
        ops_zz[(i + 1) % L] = Z
        H0 -= kron_all(ops_zz)
        ops_x = [I2] * L
        ops_x[i] = X
        H1 -= g * kron_all(ops_x)

    H_tot = H0 + H1
    evals, evecs = np.linalg.eigh(H_tot)
    E0 = float(evals[0])
    vac = evecs[:, 0]

    dt = 0.35
    U_both = expm_hermitian(H_tot, -1j * dt)
    U_0 = expm_hermitian(H0, -1j * dt)
    U_1 = expm_hermitian(H1, -1j * dt)

    def run_unitary(W0: list[int], W1: list[int]) -> list[float]:
        psi = vac.copy()
        dE = []
        for a, b in zip(W0, W1):
            if a and b:
                psi = U_both @ psi
            elif a and not b:
                psi = U_0 @ psi
            elif b and not a:
                psi = U_1 @ psi
            require(
                abs(float(np.vdot(psi, psi).real) - 1.0) <= TOL, "Unitary norm drift"
            )
            dE.append(float(np.real(np.vdot(psi, H_tot @ psi)) - E0))
        return dE

    N = 10
    full = [1] * N
    warped = [1, 0, 1, 0, 0, 1, 1, 0, 1, 0]
    skip0 = [0] + [1] * (N - 1)
    skip3 = [1, 1, 1, 0] + [1] * (N - 4)

    unitary_traces = {
        "Sync fullClock": run_unitary(full, full),
        "Sync arbitrary warp": run_unitary(warped, warped),
        "Desync ONLY at t=0": run_unitary(full, skip0),
        "Desync ONLY at t=3": run_unitary(full, skip3),
    }
    for label in ("Sync fullClock", "Sync arbitrary warp"):
        require(
            max(abs(x) for x in unitary_traces[label]) <= TOL,
            f"Unitary {label}: expected dE=0, got {unitary_traces[label]}",
        )
    u_t0 = unitary_traces["Desync ONLY at t=0"]
    u_t3 = unitary_traces["Desync ONLY at t=3"]
    require(
        u_t0[0] > 0.5 and all(abs(x - u_t0[0]) <= TOL for x in u_t0),
        f"Unitary t=0 desync did not lock in constant dE > 0.5: {u_t0}",
    )
    require(
        all(abs(x) <= TOL for x in u_t3[:3])
        and all(abs(x - u_t0[0]) <= TOL for x in u_t3[3:]),
        f"Unitary t=3 desync did not match t=0 ignition after t=3: {u_t3}",
    )

    print("[3A] Pure Unitary 4-qubit Ising Vacuum (H_tot = H_0 + H_1, [H_0,H_1] != 0):")
    for label, trace in unitary_traces.items():
        print(f"     {label:22s}: dE(t=0..9) = {[round(x, 4) for x in trace]}")
    print(
        "  -> VERIFIED [3A]: single-clock warp keeps dE=0; single-tick slip locks in "
        f"dE={u_t0[0]:.4f} identically at t=0 and t=3 (falsifying first-tick exclusivity for stationary unitary vacua)."
    )

    # Model 3B: Causal-Record / Dark-State CPTP Quantum Vacuum
    cptp_traces = check_cptp_first_tick_ignition(channel_fn=channel_fn)

    print("\n[3B] Causal-Record / Dark-State CPTP Quantum Vacuum:")
    for label, trace in cptp_traces.items():
        print(f"     {label:22s}: P(defect)  = {[round(x, 2) for x in trace]}")
    print(
        "  -> VERIFIED [3B]: strict first-tick exclusivity holds (t=0 -> P=1; sync warp and t=3 -> P=0)."
    )

    return {"unitary_traces": unitary_traces, "cptp_traces": cptp_traces}


# ---------------------------------------------------------------------------
# TESTBED 4: Horizon Chain Flip-Density & 4-Qubit Cut Observables (Bet #2)
# ---------------------------------------------------------------------------


def dynamical_trace_metrics(bits: list[int]) -> tuple[float, float, float, float]:
    """Return (freq, marginal_H, flip_density, markov1_H) for a binary chain trace."""
    n = len(bits)
    p = sum(bits) / n
    h_marg = 0.0 if p in (0.0, 1.0) else -(p * math.log(p) + (1 - p) * math.log(1 - p))
    flips = sum(1 for i in range(n - 1) if bits[i + 1] != bits[i])
    flip_density = flips / (n - 1)
    counts = {(a, b): 0 for a, b in product((0, 1), repeat=2)}
    for i in range(n - 1):
        counts[(bits[i], bits[i + 1])] += 1
    h_trans = 0.0
    for a in (0, 1):
        row = counts[(a, 0)] + counts[(a, 1)]
        if row == 0:
            continue
        pa = row / (n - 1)
        for b in (0, 1):
            if counts[(a, b)] > 0:
                q = counts[(a, b)] / row
                h_trans -= pa * q * math.log(q)
    return p, h_marg, flip_density, h_trans


def run_testbed_4() -> dict[str, object]:
    print("\n" + "=" * 78)
    print(
        "TESTBED 4: CHAIN FLIP-DENSITY & 4-QUBIT CUT ENTROPY VS. LOCAL OBSERVABLES (BET #2)"
    )
    print("=" * 78)

    # 4A: Dynamical flip-density & Markov-1 transition entropy
    N = 40
    flat_goedel = [0] + [1] * (N - 1)
    half_block = [0] * (N // 2) + [1] * (N // 2)
    sawtooth = [i % 2 for i in range(N)]
    rng = np.random.default_rng(7)
    chaotic = [int(x) for x in rng.integers(0, 2, size=N)]

    metrics_4a: dict[str, tuple[float, float, float, float]] = {}
    print("[4A] Dynamical vs. Marginal Entropy along length-40 binary chains:")
    print(
        f"     {'Trace':22s} | {'p(1)':>6} | {'H_marg':>8} | {'flip_dens':>9} | {'H(X+|X)':>8} | {'role':>11}"
    )
    for name, seq, role in [
        ("Flat Goedel", flat_goedel, "asserted"),
        ("Static 50/50 block", half_block, "asserted"),
        ("Ruler-locked sawtooth", sawtooth, "asserted"),
        ("IID random (sample)", chaotic, "exploratory"),
    ]:
        m = dynamical_trace_metrics(seq)
        metrics_4a[name] = m
        p, hm, fd, ht = m
        print(
            f"     {name:22s} | {p:>6.3f} | {hm:>8.4f} | {fd:>9.4f} | {ht:>8.4f} | {role:>11}"
        )

    require(
        metrics_4a["Flat Goedel"][2] <= 2.0 / (N - 1) + TOL,
        "Flat Goedel exceeded 2/(N-1) flip density",
    )
    require(
        abs(metrics_4a["Static 50/50 block"][1] - math.log(2)) <= TOL
        and metrics_4a["Static 50/50 block"][2] <= 2.0 / (N - 1) + TOL,
        "Static 50/50 block failed marginal/flip-density check",
    )
    require(
        abs(metrics_4a["Ruler-locked sawtooth"][1] - math.log(2)) <= TOL
        and abs(metrics_4a["Ruler-locked sawtooth"][2] - 1.0) <= TOL
        and metrics_4a["Ruler-locked sawtooth"][3] <= TOL,
        "Sawtooth trace failed H_marg=ln2, flip_dens=1, H(X+|X)=0 check",
    )
    print(
        "  -> VERIFIED [4A]: sawtooth hits flip_density = 1.0000 (separating it from the static "
        "50/50 block at 0.0256), while deterministic alternation retains H(X_{t+1}|X_t) = 0."
    )

    # 4B: 4-qubit cut (A={0,1} | B={2,3}) — report 1-body marginal invariance and
    # the named 2-body local interaction energy <H_int> separately.
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)

    bell = np.array([1, 0, 0, 1], dtype=complex) / math.sqrt(2.0)
    psi_init = np.kron(bell, bell)  # |Phi+>_{01} (x) |Phi+>_{23}

    U_cut = expm_hermitian(np.kron(X, X) + np.kron(Y, Y), -1j * (math.pi / 4.0))
    U_cut_4 = kron_all([I2, U_cut, I2])
    U_intra_2 = expm_hermitian(np.kron(X, X) + np.kron(Z, Z), -1j * (math.pi / 6.0))
    U_intra_4 = np.kron(U_intra_2, U_intra_2)

    # Named local two-body interaction Hamiltonian (negative control):
    H_int = -(kron_all([Z, Z, I2, I2]) + kron_all([I2, I2, Z, Z]))

    print(
        "\n[4B] 4-Qubit Cut (A={0,1} | B={2,3}) — Cut Entropy, 1-Body Marginals, and <H_int>:"
    )
    print("     Named interaction Hamiltonian: H_int = -Z0 Z1 - Z2 Z3")
    print(
        f"     {'step':>4} | {'S(rho_A)':>10} | {'max||rho_i-I/2|| (1-body)':>25} | "
        f"{'<H_int> (-Z0Z1-Z2Z3)':>21} | {'role':>11}"
    )
    psi = psi_init.copy()
    cut_rows: list[tuple[int, float, float, float]] = []
    for step in range(6):
        rho = np.outer(psi, psi.conj())
        assert_valid_density_matrix(rho, f"4-qubit cut state step={step}")
        rho_A = partial_trace(rho, [2, 2, 2, 2], [0, 1])
        s_a = von_neumann_entropy(rho_A)
        max_dev = max(
            float(np.linalg.norm(partial_trace(rho, [2, 2, 2, 2], [i]) - 0.5 * I2))
            for i in range(4)
        )
        e_int = float(np.real(np.vdot(psi, H_int @ psi)))
        require(
            max_dev <= TOL,
            f"4-qubit cut step={step}: 1-body marginal deviated from I/2 ({max_dev:.3e})",
        )
        cut_rows.append((step, s_a, max_dev, e_int))
        role = "asserted" if step in (0, 1) else "exploratory"
        print(
            f"     {step:>4d} | {s_a:>10.6f} | {max_dev:>25.2e} | {e_int:>21.6f} | {role:>11}"
        )
        psi = U_intra_4 @ U_cut_4 @ psi

    # Assert step 0, step 1, and local interaction negative control explicitly:
    require(cut_rows[0][1] <= TOL, f"Step 0 expected S(rho_A)=0, got {cut_rows[0][1]}")
    require(
        abs(cut_rows[1][1] - 2.0 * math.log(2)) <= TOL,
        f"Step 1 expected S(rho_A)=2 ln 2, got {cut_rows[1][1]}",
    )
    require(
        abs(cut_rows[0][3] - (-2.0)) <= TOL,
        f"Step 0 expected <H_int>=-2 for H_int=-Z0Z1-Z2Z3, got {cut_rows[0][3]}",
    )
    require(
        abs(cut_rows[1][3] - 0.0) <= TOL,
        f"Step 1 expected <H_int>=0 for H_int=-Z0Z1-Z2Z3, got {cut_rows[1][3]}",
    )
    delta_e_int = cut_rows[1][3] - cut_rows[0][3]
    require(
        abs(delta_e_int - 2.0) <= TOL,
        f"Interaction-energy negative control expected d<H_int>=+2.0 on step 0->1, got {delta_e_int}",
    )
    # Explicitly verify that 1-body marginal invariance coexists with nonzero 2-body energy shift:
    blanket_no_local_energy_change = abs(delta_e_int) <= TOL
    require(
        not blanket_no_local_energy_change,
        "Interaction-energy negative control failed to reject blanket no-local-energy-change inference",
    )
    print(
        f"  -> VERIFIED [4B]: all 1-body marginals stay I/2 (<= {TOL:.0e}), "
        "establishing invariance of single-qubit observables only; on the same step 0->1, "
        f"<H_int> for H_int = -Z0 Z1 - Z2 Z3 shifts by +{delta_e_int:.1f} (-2 -> 0), "
        "rejecting any blanket no-local-energy-change inference."
    )

    return {"metrics_4a": metrics_4a, "cut_rows": cut_rows, "delta_e_int": delta_e_int}


# ---------------------------------------------------------------------------
# TESTBED 5: Maintained Fault-Detection Self-Tests
# ---------------------------------------------------------------------------


def run_fault_detection_tests() -> None:
    print("\n" + "=" * 78)
    print("TESTBED 5: MAINTAINED FAULT-DETECTION SELF-TESTS")
    print("=" * 78)

    # Mutation 1: zero-output channel must fail state-validity check
    zero_channel: ChannelFn = lambda rho, kraus: np.zeros_like(rho)
    zero_caught = False
    zero_msg = ""
    try:
        check_happy_one_rogue_recovery(channel_fn=zero_channel)
    except AssertionError as exc:
        zero_caught = True
        zero_msg = str(exc)
    require(
        zero_caught and "trace" in zero_msg.lower(),
        f"Zero-output channel mutation was not caught by state-validity check: {zero_msg!r}",
    )
    print(f"  [PASS] Zero-output channel rejected by state validity: {zero_msg}")

    # Mutation 2: trace-preserving identity channel passes state validity,
    # and must STILL fail the intended one-rogue recovery fidelity check!
    identity_channel: ChannelFn = lambda rho, kraus: rho.copy()
    V5, kraus5, _, _ = build_happy_513_code()
    probe_state = np.outer(V5[:, 0], V5[:, 0].conj())
    assert_valid_density_matrix(
        identity_channel(probe_state, kraus5), "identity-channel validity baseline"
    )
    id_caught = False
    id_msg = ""
    try:
        check_happy_one_rogue_recovery(channel_fn=identity_channel)
    except AssertionError as exc:
        id_caught = True
        id_msg = str(exc)
    require(
        id_caught and "1-rogue recovery failed" in id_msg,
        f"Identity-channel mutation was not caught by 1-rogue fidelity check: {id_msg!r}",
    )
    print(
        f"  [PASS] Trace-preserving identity channel rejected by fidelity check: {id_msg}"
    )

    # Mutation 3: identity channel must also fail Testbed 3B CPTP first-tick ignition
    cptp_caught = False
    cptp_msg = ""
    try:
        check_cptp_first_tick_ignition(channel_fn=identity_channel)
    except AssertionError as exc:
        cptp_caught = True
        cptp_msg = str(exc)
    require(
        cptp_caught and "CPTP t=0 desync" in cptp_msg,
        f"Identity-channel mutation was not caught by Testbed 3B ignition check: {cptp_msg!r}",
    )
    print(f"  [PASS] Identity channel rejected by CPTP ignition check: {cptp_msg}")


def main() -> None:
    run_testbed_1()
    run_testbed_2()
    run_testbed_3()
    run_testbed_4()
    run_fault_detection_tests()


if __name__ == "__main__":
    main()
