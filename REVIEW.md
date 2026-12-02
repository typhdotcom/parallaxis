State: COMPLETE
Turn: none
Candidate: xrvvnyosovxznwkwrsnqrxuttoyotovm / 7156b451987124568570263fcce935bc01f302aa

# Objective and verdict

Accepted: the `QuantumNoCloning.lean` milestone derives the nontrivial-logical
Singleton inequality from exact reference decoupling, establishes the
repetition-code sharp cliff and its failed erasure-decoupling condition, and
proves exact HaPPY logical channels for all 32 boundary freeze patterns under
`K = S H`. The concrete HaPPY channels discharge the earlier conditional
channel-separation hypotheses. No new findings remain; D1–D13 remain closed.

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
- Preserve `QuantumNoCloning.lean`'s bipartite purity identity and complementary
  no-decoupling theorem. `quantum_singleton_from_no_cloning` requires an
  isometric encoder with at least two logical basis states and reference
  decoupling on every site subset of size at most `d - 1`; it derives
  `2 * d - 1 ≤ n` without assuming a coding bound.
- Preserve the distinction between that general theorem's combinatorial
  `unknownGapWidth` and channel nonunitarity. The positive radius-gap bound
  does not establish nonunitarity for arbitrary codes, recovery maps, or
  transversal gates. The HaPPY channel formulas establish it for the concrete
  `happyV`, `happyRecovery`, and `cliffordK` in this module.
- Preserve the all-input repetition-code sharp cliff under transversal X and
  its site-0 reference-decoupling failure. Preserve the exact HaPPY encoder,
  16-syndrome Knill–Laflamme identity, CPTP recovery, and transversal identity
  `K^⊗5 happyV = happyV (-K)`; the global minus sign disappears in the channel.
- The new concrete separation is for single-block freeze patterns. It does
  not replace the independently accepted multi-layer numerical radial tree,
  its common boundary pattern, actual wire marginals, or migration evidence.

# Accepted result and evidence

`DecoupledOnSites` uses the encoded maximally entangled reference, an explicit
site/complement partition, and the actual site marginal. In the Singleton
proof, a violation of `2 * d - 1 ≤ n` would partition all sites into two sets
of size at most `d - 1`. Applying the two decoupling hypotheses contradicts
the proved complementary purity identities. Isometry normalizes the encoded
reference; no recovery conclusion or Singleton inequality is hidden in the
definition.

`rep3_sharp_cliff_all_quantum_states` is equality of linear maps, covering
coherent and mixed inputs across all eight freeze patterns. Its companion
result establishes both physical single-site Z acting as logical Z and the
failure of `DecoupledOnSites rep3V {0}`.

`happy513_three_phase_channels` evaluates the actual encoded, recovered,
decoded channel for every freeze subset. Writing `D` for `depolChannel Bool`:

| Frozen sites | Exact logical channel |
| --- | --- |
| 0 or 1 | `conjMap K` |
| 2 | `(1/4) conjMap K + (3/4) D` |
| 3 | `(1/4) conjMap 1 + (3/4) D` |
| 4 or 5 | `conjMap 1` |

The Gaussian-integer evaluations are proved equal to the complex matrix
expressions, and finite witness checks use kernel-checked `decide`.
Recovery completeness follows from the 16 orthogonal two-dimensional syndrome
spaces. The channel-separation corollary proves uniform-marginal invariance,
non-pure Choi states for both horizon representatives, and separation of each
horizon from exact freeze and tick at channel and Choi levels.

An independent dense probe reconstructed `happyV` from its sign formula and
compared it with the production Python encoder, recovery, and tick. Results:

- Encoder residual up to global phase: `1.84e-16`.
- Code-projector residual: `2.65e-16`.
- Transversal `K^⊗5 V = -V K` residual: `4.44e-16`.
- Maximum normalized-Choi residual against the formulas over all 32
  production freeze subsets: `4.99e-16`.
- Both horizon normalized-Choi spectra: `[3/16, 3/16, 3/16, 7/16]`.
- Separate direct repetition-code calculation over all eight subsets:
  normalized-Choi residual `0` against the sharp-cliff formulas.

# Verification

- Reviewer ran `nu tasks.nu build`: passed (9073 jobs).
- Reviewer ran `nu tasks.nu axioms` and checked all 144 reported declarations:
  only `propext`, `Classical.choice`, and `Quot.sound` (or no axioms).
- Inspected the new definitions, hypotheses, finite-evaluation bridges,
  recovery construction, channel formulas, README, and audit entries.
  No `sorry`, `native_decide`, new axioms, or unsafe proof substitutions
  were found in the new module.
- Independent dense encoder and all-pattern channel probes passed as above.
  Python source is unchanged; preceding full quantum and radial evidence
  remains applicable. Temporary review probes were removed after use.
- Pre-commit gate: `nix flake check`. This verdict changes only `REVIEW.md`;
  README describes the current results and no version bump is needed.

# Handoff

The QuantumNoCloning milestone is accepted. `REVIEW.md` is COMPLETE; no worker
action remains for this round.
