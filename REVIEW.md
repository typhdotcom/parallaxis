State: COMPLETE
Turn: none
Candidate: xrtvuwznkylklxpnvvzsnzpvyxtunuok / 03e6da8d09d488406de78bda81c8613285100ebb

# Objective and verdict

Accepted: the QuantumRadial milestone now connects independent Bernoulli
boundary freezes to the exact HaPPY tree-channel average at every depth and
establishes its infinite-depth channel and normalized Choi limits. D14 is
closed; no new findings remain.

The reviewed submission is `xwqkormv / 8553c6c8`, identifying the finalized
candidate above. The initial working copy was clean.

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
- The QuantumNoCloning concrete separation is for single-block freeze patterns. It does
  not replace the independently accepted multi-layer numerical radial tree,
  its common boundary pattern, actual wire marginals, or migration evidence.
- Preserve `QuantumRadial.lean`'s actual tensor product and induced logical
  channel definitions, arbitrary-real simplex closure, simplex positivity/CPTP
  results, and exact deterministic-tree coefficients at every depth.
- Preserve the common `pat3Zone` witness and `patMigrated`: their root tick
  coefficients are respectively `1` and `37/64`, with zero freeze coefficient.
  The named horizon has tick coefficient `1/4`; these are channel statements,
  separate from uniform wire marginals. These witnesses concern named subtrees,
  not every angular sector at a given radius.
- Preserve the all-input/all-site `happyV_site_marginal_uniform` result and
  the scalar majority and HaPPY iteration limits, including the critical point
  `sqrt(2/3)`, window width, and stationary lower-boundary coefficient.
- Preserve the independent Bernoulli product law, its direct finite weighted
  channel average, and the derived arbitrary-depth RG identification. The
  accepted limits concern ensemble-average channel applications and normalized
  Choi matrices in the finite-dimensional product topology; they do not assert
  samplewise or almost-sure convergence.
- Preserve the correlated-law negative control: identical one-leaf marginals
  alone do not determine the RG recurrence. The physics framing remains in force.

# Closed

- D1–D13 remain closed.
- D14 closed — explicit product weights, a direct average of deterministic
  tree channels, derived factorization and scalar identification, channel/Choi
  limits, endpoint and depth-one specializations, and the correlated-law
  negative control establish the requested result.

# Accepted result and evidence

`bernoulliTreeWeight` multiplies independent child-tree weights recursively,
starting from leaf weights `p` and `1-p`. Nonnegativity for `0 ≤ p ≤ 1`,
normalization, and every leaf's freeze marginal are proved. The canonical
finite tree type enumerates every Boolean boundary pattern.

`iidHappyTreeChannel` is defined as the finite weighted sum of the actual
`happyTreeChannel L T` maps. `iidHappyTreeChannel_succ` derives its recurrence
from those product weights and `happyBulkStep_sum_smul`; the scalar formula
is a theorem, not the definition of the average. Induction establishes
`simplexChan (happyRG^[L] (1-p)) (happyRG^[L] p)` at every depth, and simplex
invariance discharges CPTP requirements throughout.

`iidHappyTreeChannel_three_thermodynamic_phases` transfers the scalar limits
to every input matrix and to normalized Choi matrices. It establishes coherent
tick, depolarizing, and frozen ensemble-average phases on the stated intervals,
plus the stationary lower critical boundary `p = 1 - sqrt(2/3)` with a mixed
limiting Choi state. The proof uses continuity of the actual matrix entries;
the README and module header accurately state the ensemble-average scope.

The depth-one `p = 1/2` theorem gives `(17/64, 17/64, 30/64)` and separates
that average from all deterministic depth-one tick coefficients. Both endpoint
channels are proved exactly at every depth.

The correlated negative control is also a finite average of the same tree
channels under a separately defined valid distribution. Its leaf marginals
are `p`, yet its channel remains `simplexChan (1-p) p`. At `p = 1/2`, the
`(false,false)` output entry on `unitMat false false` remains `3/4`, versus
`1/2` for complete depolarization and `81/128` for the depth-one independent
average. The theorem proves nonconvergence, not just inequality at each depth.

# Verification

- Reviewer ran `nu tasks.nu build`: passed (9074 jobs).
- Reviewer ran `nu tasks.nu axioms`: all 173 declarations passed; 167 use
  only `propext`, `Classical.choice`, and `Quot.sound`, and six use no axioms.
- Reviewer inspected all added definitions and proofs, the ten audit entries,
  and README/module claims. No new axioms, `sorry`, `native_decide`, or unsafe
  proof substitutions were found.
- Prior 243-pattern and nonhomogeneous numerical checks remain applicable:
  the channel algebra and Python production paths are unchanged. D14 adds
  exact finite-sum and limit proofs; further numerical repetition is unnecessary.
- Pre-commit gate: `nix flake check`. This verdict changes only `REVIEW.md`;
  README is current and no version bump is needed.

# Handoff

D14 and the QuantumRadial milestone are accepted. `REVIEW.md` is COMPLETE;
no worker action remains for this round.
