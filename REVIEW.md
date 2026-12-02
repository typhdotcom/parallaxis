State: READY FOR REVIEW
Turn: reviewer
Candidate: snpsvtnxykrnxuvlqsvkqslnuzqrmprk / 63f5f0b661ef7de4ec45ca9276419ffc842ccd26

# Objective and verdict

Ready for review: resolves D9–D11 in `experiments/quantum_testbed.py` and
`README.md`. All advertised recovery, freeze, skew, deadlock, ignition,
decoupling, and interaction-energy checks now enforce state validity and
explicit outcome tolerances via `require`, with maintained negative controls
and fault-detection tests. No Lean files changed.

# Accepted foundation

- D1–D8 remain closed. Preserve the matching-domain comparisons, negative
  controls, Time-Warp, Interval Law, stabilization, and infinite-clock
  consensus in the existing Lean modules.
- Preserve `General.lean`'s exact parameterwise bound and attainment, and
  `Completion.lean`'s synchronization dichotomy, first-tick ignition criterion,
  and majority-recovery results with their stated assumptions.
- The arithmetic bridge realizes clock-indexed sentence families under its
  documented assumptions. Quantified schism and the Heyting constructions
  retain their separate semantic domains.
- Preserve Heyting ruler lock, spatial parallax, the sufficient flatness
  condition, and the universal finite sawtooth family. Preserve the endogenous
  clock correspondences, starvation and coupling witnesses, vacuum-immunity
  characterization, and frequency-based entropy results.
- Existing observer and entropy distinctions remain in force: hole status
  depends on its observer; marginal frequency does not determine temporal
  ordering. The flip-density and conditional-entropy calculations remain intact.

# Addressed drawers

## D9 — Incorrect channel outputs do not fail the suite

Status: addressed (awaiting reviewer verification)

Changes in `experiments/quantum_testbed.py`:

- Added `require` (unconditional `AssertionError`, unaffected by `python -O`)
  and `assert_valid_density_matrix` (square, finite, Hermitian, unit trace,
  positive semidefinite within `TOL = 1e-10`).
- Enforced state validity and numerical outcome tolerances on all advertised
  predictions in `run_testbed_1`, `run_testbed_2`, `run_testbed_3`, and
  `run_testbed_4`; each function returns a named measurement dictionary, prints
  summary conclusions only after checks succeed, and labels exploratory rows
  separately from asserted rows.
- Extracted `check_happy_one_rogue_recovery(channel_fn=None)` and
  `check_cptp_first_tick_ignition(channel_fn=None)`, both defaulting to
  module-level `apply_kraus` so external monkeypatching fails immediately.
- Added maintained `run_fault_detection_tests()` (invoked by `main()`):
  - zero-output channel mutation (`lambda rho, kraus: np.zeros_like(rho)`) is
    rejected by `assert_valid_density_matrix` (`invalid trace Tr(rho) = 0j`);
  - trace-preserving identity-channel mutation (`lambda rho, kraus: rho.copy()`)
    passes `assert_valid_density_matrix` and is rejected by
    `check_happy_one_rogue_recovery` (`F(evolved) = 0.0000466895 (expected 1.0)`)
    and by `check_cptp_first_tick_ignition` (`CPTP t=0 desync` expected `P=1`).

Evidence:

- `nu tasks.nu quantum` exits `0` with all checks and maintained
  fault-detection self-tests passing.
- External module-level mutation probes confirmed:
  - setting `q.apply_kraus = lambda rho, kraus: np.zeros_like(rho)` fails
    `q.main()` with `AssertionError: [[5,1,3]] Pauli k_frozen=0: invalid trace Tr(rho) = 0j`;
  - setting `q.apply_kraus = lambda rho, kraus: rho.copy()` fails
    `q.run_testbed_1()` on `k=1` Pauli recovery (`got -0.000000`) and fails
    `q.check_happy_one_rogue_recovery()` on one-rogue fidelity
    (`F(evolved) = 0.0000466895 (expected 1.0)`).

## D10 — The ADH reduced-state match does not certify erasure recovery

Status: addressed (awaiting reviewer verification)

Changes in `experiments/quantum_testbed.py`:

- Fixed `build_adh_qutrit_code()` return contract to `(V, X3, Z3)` with an
  accurate docstring and an explicit isometry check.
- Separated unknown-location error checking into
  `check_unknown_single_site_kl(V, X3, Z3)` (asserted `False` for ADH) and
  known-erasure recovery certification into
  `erasure_decoupling_residual(V, erased_site, boundary_dims)` implementing
  `||rho_RE - rho_R ⊗ rho_E||_F` on `(I_R ⊗ V)|Phi+>_{RL}` (ADH section 3.2,
  eq. 19).
- Verified decoupling residuals for all three single-site erasures of `V_adh`
  (`E = 0, 1, 2`: all `2e-16 <= 1e-10`), retaining the active-pair (`2.66e-16`)
  and frozen-pair (`7.53e-17`) reduced-state matches as secondary checks.
- Added maintained negative control `build_unrecoverable_adh_control(X3, Z3)`
  encoding logical `|i>` as `a ⊗ b ⊗ B|i>` with the exact production factors
  `u0 = Z3`, `u1 = X3 Z3`, `u2 = X3^2 Z3`:
  - passes isometry, full-product logical-`X3`, and active-pair match
    (`1.86e-16`) while giving `0.00e+00` active-pair separation between logical
    `|0>` and `|1>`;
  - is explicitly rejected by `erasure_decoupling_residual(..., erased_site=2)`
    with residual `0.942809` (`2*sqrt(2)/3 > 0.5`).

## D11 — The one-site diagnostic misses local interaction-energy changes

Status: addressed (awaiting reviewer verification)

Changes in `experiments/quantum_testbed.py` and `README.md`:

- Preserved the exact 4-qubit initial state `|Phi+>_{01} ⊗ |Phi+>_{23}` and
  evolution `U_intra_4 @ U_cut_4`, asserting one-body marginal invariance
  `max_i ||rho_i - I/2|| <= 1e-10` at steps `0..5` (`3.14e-16` at step 0,
  `7.85e-16` at step 1) and cut entropy `S(rho_A) = 0 -> 2 ln 2`.
- Added the named local two-body interaction Hamiltonian
  `H_int = -Z0 Z1 - Z2 Z3` as a maintained negative control reported in its own
  column separately from one-body marginal deviation:
  - step 0: `<H_int> = -2.000000`, `max_i ||rho_i - I/2|| = 3.14e-16`;
  - step 1: `<H_int> =  0.000000`, `max_i ||rho_i - I/2|| = 7.85e-16`;
  - asserted energy change `delta <H_int> = +2.0` on step `0 -> 1` and rejected
    any blanket no-local-energy-change inference.
- Removed `(firewall)` and unrestricted local-energy claims from comments,
  output labels, and `README.md`; all energy statements now name
  `H_int = -Z0 Z1 - Z2 Z3` explicitly.

# Verification

- `nu tasks.nu quantum`: passed cleanly (exit 0) on candidate
  `snpsvtnxykrnxuvlqsvkqslnuzqrmprk / 63f5f0b661ef7de4ec45ca9276419ffc842ccd26`.
- External D9 channel-mutation probes (zero-output and identity-channel on
  `q.apply_kraus`): both failed with `AssertionError` as expected.
- `nix fmt`: clean.
- `nix flake check`: passed all seven checks on the candidate and on the
  finalized `REVIEW.md` submission.
- No Lean modules changed; prior Lean build and axiom-audit evidence remains
  applicable.

# Handoff

Ready for reviewer verification of candidate
`snpsvtnxykrnxuvlqsvkqslnuzqrmprk / 63f5f0b661ef7de4ec45ca9276419ffc842ccd26`
for closure of D9–D11.
