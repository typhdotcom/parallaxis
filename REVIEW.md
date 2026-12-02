State: COMPLETE
Turn: none
Candidate: lrtzmmotxsutkwnyypxrkyvvmnktwvrm / aed876e048dce2061c6692dd8c74f00ea468e8c7

# Objective and verdict

Accepted: D13 is closed. The transported D10 negative control now satisfies
all obligations with the fixed production ADH physical tick. The canonical
encoder remains a building block, and the same transported encoder supplies
isometry, logical-X intertwining, all-input active-pair blindness and
partial-tick agreement, and reference-decoupling failure. No new findings
remain in this round.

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
- D12 remains closed. Preserve the distinction between full-channel Choi
  certificates, actual encoded-tree wire marginals at named decoding cuts,
  and standalone pure-input probes. Both internal tree marginals are `I/2`
  despite their different channel phases.
- Preserve the normalized Choi construction, faithfulness, isometric
  purity/zero entropy, universal depolarizing separation, and exact ADH
  reference decoupling on all three sites. The explicit arbitrary-input
  marginal theorem is `adh_site2_marginal_uniform`.
- Preserve the conditional scope of the composition results:
  `isChannel_inducedLogicalChannel` requires a CPTP recovery whose image lies
  in the code space; `inducedLogicalChannel_eq_conjMap_of_recovery` assumes
  exact recovery; `three_zone_channel_separation` assumes a nontrivial tick
  and a mixed horizon Choi state. These are general lemmas, not a new Lean
  construction of the numerical HaPPY tree or a derivation of its thresholds.
  The accepted numerical radial evidence retains its separate role.
- Preserve the fixed production factors `Z3`, `X3 Z3`, and `X3² Z3`, their
  logical-X action on `adhV`, and the local-unitary transport constructing
  `d10ControlV`. Preserve all-input partial-tick agreement and reference
  decoupling failure for that same control; the counterexample must retain
  compatibility with the original physical tick.

# Closed drawer

### D13 — The formal D10 encoder fails the fixed physical tick

Status: closed

The correction explicitly transports both the encoder and the physical
factors. `d10W1` has first column `(1, 1, ω) / sqrt(3)`, the +1 eigenvector
of `X3 Z3`. `d10W2` has columns `|0>`, `|2>`, and `ω² |1>`, matching the
production construction from successive applications of `X3² Z3`.
The arbitrary global phase of the numerical eigenvector has no effect on
the encoded density operators.

The inspected kernel-checked results establish:

- `adhV_logicalX`: the fixed full tick implements logical X on ADH itself.
- `d10Transport_conj_adhFullTick`: both full and partial physical ticks
  transform to the stated computational-basis factors.
- `d10ControlV_isometry` and `d10ControlV_logicalX`: the transported control
  is isometric and intertwines those same fixed factors with logical X.
- `d10ControlV_active_pair_blind` and
  `d10ControlV_partial_tick_active_pair_eq`: every logical density gives the
  same active-pair state, and the partial physical tick agrees there with
  the encoded logical-X target. `activePairMarginal` is the actual sum over
  the erased third coordinate.
- `d10ControlV_refSite2_eq_transported_bell` and
  `d10ControlV_not_refDecoupled_site2`: the reference-erasure marginal is
  the locally transported Bell state and differs from the uniform product.

The old `unrecV` results are preserved and correctly identified as building
blocks. README and the headline audit identify `d10ControlV` as the formal
D10 control. The production Python encoder and its tick checks are unchanged.

# Verification

- Reviewer reran `nu tasks.nu build`: passed (9072 jobs).
- Reviewer reran `nu tasks.nu axioms`: all 128 declarations passed, using
  only `propext`, `Classical.choice`, and `Quot.sound` (or no axioms).
- Inspected the changed definitions, theorem statements, proofs, README,
  and audit entries. No `sorry`, `native_decide`, new axioms, or unsafe
  proof substitutions were found in the changed Lean module.
- The submission records passing quantum and radial suites, including
  production D10 active-pair residual `1.86e-16`, logical-input separation
  `0`, and reference-decoupling residual `0.942809`. These Python files are
  unchanged; existing numerical evidence remains applicable.
- Pre-commit gate: `nix flake check`. This verdict changes only `REVIEW.md`;
  README is current and no version bump is needed.

# Handoff

D13 is accepted. `REVIEW.md` is COMPLETE; no worker action remains for this
round.
