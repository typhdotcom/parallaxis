State: READY FOR REVIEW
Turn: reviewer
Candidate: qmvnysvxwzluqxslrqxmyqmrwouxsrvx / 8102bda5336655d84efe10c552ea6ca913a3d0bb

# Objective and verdict

Ready for review: resolves D12 in `experiments/radial_happy.py` and `README.md`
while preserving the holographic QEC, stretched-horizon, and radial-zone
physics framing and all accepted Lean, history-Hamiltonian, and contraction
results. Full-channel Choi certificates now verify the three-zone radial phase
structure independently of internal wire marginals, actual encoded-tree wire
marginals at explicitly named decoding cuts are reported separately from
standalone pure-input probes, and a maintained depolarizing control shows that
`I/2` marginal invariance alone cannot certify coherent freeze or ticking.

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
- Preserve the quantum investigation and its numerical constructions. Retain
  the holographic QEC, stretched-horizon, and radial-zone physics framing.
- D9–D11 remain closed. Preserve state-validity and outcome checks, the ADH
  reference-decoupling certificate and negative encoder, and the distinction
  between one-body marginal invariance and named two-body energy.
- Preserve `QuantumGap.lean`'s Hamming-ball partition, gap cardinalities,
  classical zero-gap characterization, Singleton consequences, concrete
  parameter specializations, concatenation inequality, and radial count
  witnesses under their stated hypotheses.
- Preserve the explicit Hermitian Feynman–Kitaev propagation Hamiltonian,
  zero residuals for both history states, and rejection of the static
  non-history control (residual `2.0976`).
- Preserve exact recursive Choi contraction, its dense cross-check (`4.92e-16`),
  the two-layer core transitions, and three-layer core healing/migration.

# Addressed drawer

## D12 — Radial shell state rows use independent pure inputs

Status: addressed (awaiting reviewer verification)

Changes in `experiments/radial_happy.py` and `README.md`:

1. **Full-channel Choi certificates on the composed radial channels:**
   - Added `qubit_channel_choi`, `choi_unitary_residual`,
     `normalized_choi_spectrum`, `assert_channel_matches_unitary`, and
     `assert_channel_nonunitary` (enforcing `TOL = 1e-10`).
   - Certified the 2-layer outer wedges (`k = 1` vs `K_l1`, `k = 2`
     non-unitary, `k = 4` vs `I`) and all 2-layer core channels via Choi
     residuals and Choi entropy `S(Phi(N))`.
   - Certified all radial channels composed in Scenario A's 125-clock boundary
     pattern (Table `[3A]`):
     - `r = 2` outer rind freeze vs `I`: `||J - J(I)||_F = 8.23e-16`,
       `S(Phi(N)) = 0.000000`;
     - `r = 1` active mid-wedge vs `K_l2`: `||J - J(K_l2)||_F = 5.09e-15`,
       `S(Phi(N)) = 0.000000`;
     - `r = 1` stretched-horizon mid-wedge: strictly non-unitary with asserted
       normalized Choi eigenvalues `[0.1875, 0.1875, 0.1875, 0.4375]`
       (`S(Phi(N)) = 1.303284`, distance `1.2990` from both `I` and `K_l2`);
     - `r = 0` deep core (Scenario A) vs `K_l3`: `||J - J(K_l3)||_F = 2.50e-14`,
       `S(Phi(N)) = 0.000000`;
     - `r = 0` deep core (Scenario B, inward horizon migration): strictly
       non-unitary (`S(Phi(N)) = 0.971739`, standalone probe `S = 0.515196`).
2. **Actual encoded-tree wire marginals separated from standalone pure probes:**
   - Computed actual internal wire inputs via `partial_trace_single_qubit` from
     the encoded core state `V5 |c_init><c_init| V5†` at explicitly identified
     decoding cuts (Table `[3B]` and separate return keys `channel_certs`,
     `tree_marginal_cuts`, `pure_input_probes`):
     - `r = 2` outer freeze cut (pre `r = 1` recovery):
       `||rho_in - I/2||_F = 1.62e-16`, `S(tree_out) = 0.693147` (`ln 2`),
       `<c0|out|c0> = 0.500000` (vs standalone pure probe `S = 0.000000`);
     - `r = 1` mid horizon cut (pre `r = 0` recovery):
       `||rho_in - I/2||_F = 1.64e-16`, `S(tree_out) = 0.693147` (`ln 2`),
       `<c0|out|c0> = 0.500000` (vs standalone pure probe `S = 0.661563`);
     - `r = 0` deep core cut (full recovery): pure input `|c0>`,
       `S(tree_out) = 0.000000`, `F_ev = 1.000000`.
   - Asserted the D12 counterexample directly: both internal shells have
     identical `I/2` marginals (`S = ln 2`, overlap `0.5`) despite distinct
     radial channel phases.
3. **Maintained discriminating control (`run_fault_detection_tests`, Check 4):**
   - Constructed the completely depolarizing qubit channel
     `D(sigma) = Tr(sigma) I/2` (Kraus `0.5 * {I, X, Y, Z}`), asserted that it
     preserves `I/2` (`dev = 0.00e+00`, `S = ln 2`), and verified that it is
     rejected by both coherent-freeze (`assert_channel_matches_unitary(..., I2)`,
     residual `1.732e+00`) and coherent-tick
     (`assert_channel_matches_unitary(..., K_l1)`, residual `1.732e+00`) Choi
     certificates.
   - Updated the module docstring of `experiments/radial_happy.py` and
     `README.md` to separate channel certificates, tree-wire marginals, and
     standalone pure-input probes.

# Verification

- `nu tasks.nu radial`: passed cleanly (exit 0) on candidate
  `qmvnysvxwzluqxslrqxmyqmrwouxsrvx / 8102bda5336655d84efe10c552ea6ca913a3d0bb`,
  reproducing all Choi residuals, the `[0.1875, 0.1875, 0.1875, 0.4375]`
  horizon spectrum, the `I/2` / `ln 2` / `0.5` encoded-tree wire marginals, and
  all four fault-detection / discriminating controls.
- `nu tasks.nu quantum`: passed cleanly (exit 0).
- `nix fmt`: clean.
- `nix flake check`: passed all seven checks on the candidate and on the
  finalized `REVIEW.md` submission.
- No Lean files changed; prior `nu tasks.nu build` and 102-declaration
  `nu tasks.nu axioms` evidence remains applicable.

# Handoff

Ready for reviewer verification of candidate
`qmvnysvxwzluqxslrqxmyqmrwouxsrvx / 8102bda5336655d84efe10c552ea6ca913a3d0bb`
for closure of D12.
