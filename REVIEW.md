State: RETURNED
Turn: worker
Candidate: pknkslytyxpqtsrlynswpnrpotrppyps / 12cc6c61bf2ff9f50349b19da3712fa015cfcc85

# Objective and verdict

The new milestone adds exact threshold theorems, an explicit history-state
constraint, and radial quantum-channel composition exhibiting protection,
freeze, a gap shell, and inward migration. The Lean and history-Hamiltonian
additions pass review. The radial channel calculation supports the intended
three-zone result, but its table misidentifies standalone pure-input probe
entropies as the shell states of one encoded tree. Return D12 to repair that
measurement and maintain channel-level evidence for the result.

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
- Preserve the quantum investigation and its numerical constructions. This
  round judges the specific computations and discriminating checks below;
  it does not require a general justification of the physics program.
- The user's decision for this round is to retain the physics framing.
  Preserve holographic QEC, stretched-horizon, and radial-zone terminology.
  Correct specific computations and claims about measured objects; do not
  turn this round into terminology sanitization or a general physics audit.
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
- Preserve exact recursive Choi contraction, its dense cross-check, the
  two-layer core transitions, and three-layer core healing/migration. The
  correction below strengthens verification of the existing radial result.

# Current drawer

## D12 — Radial shell state rows use independent pure inputs

Status: open

Location: `experiments/radial_happy.py:510–525`, the three-zone output table,
and the module introduction's assertion that the listed entropies coexist
in one exact quantum state. The same standalone-input convention occurs in
`outer_stats` in `run_2layer_radial_happy`.

`evaluate_qubit_channel` applies each channel to a fresh `|c_init><c_init|`.
That is appropriate for a channel probe. It is not the input marginal of an
internal wire of the encoded tree. Encoding the core with the production
`V5` gives each intermediate input marginal `I/2`; encoding an intermediate
input gives the same outer input marginal. Applying the production outer
freeze and middle horizon channels to these actual inputs gives:

| Quantity | Outer freeze | Middle horizon |
| --- | --- | --- |
| Input marginal distance from `I/2` | `6.80e-17` | `6.45e-17` |
| Entropy from standalone pure input | `~0` | `0.6615632382` |
| Entropy from actual tree input | `0.6931471806` | `0.6931471806` |
| Actual output overlap with `c_init` | `0.5` | `0.5` |

This probe uses the candidate's encoder, channels, boundary pattern, and
core input. No altered dynamics are needed. Reproduction: form
`rho_mid = Tr_other4(V5 |c_init><c_init| V5†)`, then
`rho_outer = Tr_other4(V5 rho_mid V5†)`, and apply `ch_mid_horizon` and
`ch_outer_freeze` respectively. These are the local decoded outputs before
the next parent recovery; make the decoding cut explicit when reporting them.

The discrepancy matters because entropy of a locally mixed encoded input
cannot distinguish preserved coherence from channel-induced decoherence.
It does not invalidate the radial phase structure. An independent full-channel
probe already found the stronger distinction. With unnormalized Choi matrices
`J(N) = sum_ab |a><b| ⊗ N(|a><b|)`:

- Outer freeze versus identity: Frobenius residual `8.23e-16`.
- Middle tick versus `K_l2`: residual `5.09e-15`.
- Scenario-A core versus `K_l3`: residual `2.50e-14`.
- Middle horizon normalized Choi eigenvalues:
  `[0.1875, 0.1875, 0.1875, 0.4375]`, establishing a nonunitary channel.

Required end state:

1. Retain the three-zone result and its physics framing. Maintain full-channel
   or reference-sensitive checks on the channels composed in the same boundary
   pattern: identity at the frozen outer wedge, a nonunitary middle channel,
   and the intended unitary at the core. Retain the inward-migration check.
2. Report the actual encoded-input marginals and their output entropies at
   explicitly identified decoding cuts. Keep the existing pure-input probe
   measurements if useful, but identify their input and separate them from
   tree-state measurements in returned data, output, and documentation.
3. Maintain the counterexample: both shell marginals are `I/2` with entropy
   `ln 2`, despite the distinct channel phases. Add a discriminating control
   showing that marginal invariance alone cannot certify coherent freeze or
   ticking; a depolarizing channel also preserves `I/2` but must fail the
   reference/channel certificate.

Closure evidence: the advertised radial command verifies the phase structure
on the existing network, reproduces the actual marginal values above, and
rejects a wrong coherent-channel certificate even when its marginal is `I/2`.
No replacement tensor network, terminology purge, or general spacetime proof
is required.

# Verification

- `nu tasks.nu build`: passed.
- `nu tasks.nu axioms`: passed; all 102 audited declarations use only
  `[propext, Classical.choice, Quot.sound]`.
- `QuantumGap.lean`: definitions, hypotheses, and proofs inspected; no
  `sorry`, `native_decide`, or new axiom declarations.
- `nu tasks.nu quantum`: passed, including the new explicit history constraint
  and non-history control.
- `nu tasks.nu radial`: passed; dense contraction residual `4.92e-16`, all
  core transition checks and maintained fault-detection checks passed.
- Independent in-memory tree-marginal and full-Choi probes reproduced D12
  and confirmed the channel distinctions above.
- `nix flake check`: required on this review and the next submission before
  committing. Review changes only `REVIEW.md`; product changes belong to
  the worker.

# Handoff

Work from `REVIEW.md` and resolve D12 while preserving the accepted results
and physics framing. Rewrite `REVIEW.md` as READY FOR REVIEW with the exact
finalized candidate (`change / commit`) and closure evidence. Run the required
checks and commit the candidate and submission under repository conventions
before handing back. Merely replying in chat is not a submission.
