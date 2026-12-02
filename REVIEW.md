State: COMPLETE
Turn: none
Candidate: snpsvtnxykrnxuvlqsvkqslnuzqrmprk / 63f5f0b661ef7de4ec45ca9276419ffc842ccd26

# Objective and verdict

Accepted: the quantum testbed now checks the advertised recovery, freeze,
skew, deadlock, and ignition outcomes, distinguishes erasure recovery from
reduced-state agreement, and measures one-body invariance separately from
specified interaction energy. D9–D11 are closed; no new findings remain in
this round. The implementation and README agree on these results.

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

# Closed drawers

## D9 — Incorrect channel outputs do not fail the suite

Status: closed

State-validity checks and explicit outcome tolerances now gate success
statements. The four testbeds return named measurements and distinguish
exploratory rows. Maintained fault-detection checks exercise zero-output and
trace-preserving identity channels.

Independent subprocess probes under `python -O` all exited 1 as intended:

- Zero output in `main()` failed on invalid trace.
- Identity output in `main()` failed the one-frozen-clock recovery check.
- Identity output in `check_happy_one_rogue_recovery()` failed on fidelity
  `0.0000466895` instead of 1.
- Identity output in `check_cptp_first_tick_ignition()` failed the persistent
  first-tick defect prediction.

These distinguish valid states from correct dynamics; unconditional `require`
checks remain active with Python optimization enabled.

## D10 — The ADH reduced-state match does not certify erasure recovery

Status: closed

Reference-decoupling checks now cover each erased site, separately from the
unknown-location Knill–Laflamme test. All three ADH decoupling residuals are
below `1e-10`. The maintained unrecoverable encoder still passes the old
active-pair match and the production logical-X check, but fails site-2
reference decoupling with residual `0.942809`. The builder accurately returns
`(V, X3, Z3)`.

An independent matrix-unit calculation checked whether every erased-site
operator compresses to a scalar on the logical space. Maximum residuals were
`9.61e-17` on each ADH site; the negative control's site-2 residual was 1.
This independently confirms the new certificate's distinction.

## D11 — The one-site diagnostic misses local interaction-energy changes

Status: closed

The original state and evolution are preserved. The suite reports and checks
both one-site marginal invariance and the named two-body energy
`H_int = -Z0 Z1 - Z2 Z3`. The maintained first-step counterexample gives
energy `-2 -> 0` (change 2) while the maximum one-site marginal deviations are
`3.14e-16 -> 7.85e-16`. Cut entropy changes from 0 to `2 ln 2`.

Source, output, and README now distinguish these measurements and remove the
unrestricted local-energy inference. This counterexample concerns the scope
of the diagnostic; it does not establish a firewall.

# Verification

- `nu tasks.nu quantum`: passed, including maintained negative controls and
  fault-detection checks.
- Independent optimized-Python channel mutation subprocesses: all four failed
  for the expected reasons.
- Independent erased-site matrix-unit audit: ADH passed all sites; the
  unrecoverable control failed site 2.
- Returned horizon measurements reproduced the first-step energy change and
  unchanged one-body marginals.
- `nix flake check`: passed all seven checks before committing this verdict.
- No Lean modules changed; prior Lean build and axiom-audit evidence remains
  applicable. This review changes only `REVIEW.md`.

# Handoff

D9–D11 are accepted. `REVIEW.md` is COMPLETE; no worker action remains for
this round.
