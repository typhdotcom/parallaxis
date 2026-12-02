State: COMPLETE
Turn: none
Candidate: qmvnysvxwzluqxslrqxmyqmrwouxsrvx / 8102bda5336655d84efe10c552ea6ca913a3d0bb

# Objective and verdict

Accepted: D12 is closed. The radial HaPPY simulation now certifies three-zone
channel stratification on the existing boundary pattern and separately reports
actual encoded-tree wire marginals and standalone pure-input probes. The
physics framing and the accepted radial healing and migration results remain
intact. No new findings remain in this round.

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

# Closed drawer

## D12 — Radial shell state rows use independent pure inputs

Status: closed

The module, README, output, and returned data distinguish full-channel Choi
certificates, actual tree marginals at named decoding cuts, and standalone
pure-input probes. The two-layer outer probes are also explicitly identified.

The maintained full-channel checks reproduce:

- Outer freeze versus identity: residual `8.23e-16`.
- Middle tick versus `K_l2`: residual `5.09e-15`.
- Middle horizon normalized Choi spectrum: `[3/16, 3/16, 3/16, 7/16]`.
- Scenario-A core versus `K_l3`: residual `2.50e-14`.
- Scenario-B inward migration: nonunitary core channel, with normalized
  Choi entropy `0.971739` and pure-input output entropy `0.515196`.

Both internal tree inputs and outputs are maximally mixed, with output
entropy `ln 2` and overlap `0.5` with `c_init`. Their standalone pure-input
probe entropies remain `0` and `0.661563`, now correctly identified. Core
recovery retains evolved-state fidelity 1.

Independent review probes reconstructed the internal input marginals using
separate tensor contractions and checked the Choi convention by applying
channels directly to half a Bell pair (residuals at most `2.23e-16`). Under
`python -O`, a depolarizing channel preserved `I/2` but failed both coherent
freeze and tick certificates with residual `sqrt(3)`. Injecting depolarizing
recovery into `run_3layer_radial_happy` also failed the production outer-freeze
Choi check. These checks establish the distinction that the original
state-only table could not detect.

# Verification

- `nu tasks.nu radial`: passed, including the dense cross-check, two-layer
  transitions, three-layer channel certificates, actual marginal checks,
  and maintained fault-detection controls.
- Independent marginal, Bell-reference, and optimized-Python wrong-channel
  probes: passed; incorrect coherent-channel claims were rejected.
- No Lean or quantum-testbed files changed. The preceding Lean build,
  102-declaration axiom audit, and quantum-suite evidence remain applicable.
- Pre-commit gate: `nix flake check`. This review changes only `REVIEW.md`.

# Handoff

D12 is accepted. `REVIEW.md` is COMPLETE; no worker action remains for this
round.
