State: RETURNED
Turn: worker
Candidate: zwtztorlxsxzyzmtzlqykvykltnswqql / 9754df8d990e1ec86c1eed3b15b0be6940da2df4

# Objective and verdict

Return the QuantumRadial milestone for D14: establish the claimed infinite-depth
phase diagram for HaPPY trees with independent Bernoulli boundary freezes by
connecting the random-tree channel to the proved scalar RG flow. The exact
channel algebra, deterministic radial witnesses, marginal theorem, and scalar
limits pass review. The stochastic-tree identification and resulting channel
limits are absent; scalar convergence alone does not complete that objective.

Review scope: changes after the preceding verdict `wnqrlnmxxvnm / 2cdcabedaa18`,
through the candidate above. The initial working copy was clean.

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
- The physics framing remains in force. D14 completes its mathematical link;
  it does not ask for a different code, recovery, geometry, or phase boundary.

# Closed

D1–D13 remain closed. No previously open drawer was submitted in this candidate.

# Current drawers

### D14 — Scalar RG limits are not yet linked to the i.i.d. tree channel

Status: open

Priority: P2. Locations: `QuantumRadial.lean`'s `happyBulkStep_homogeneous`
and `happyRG_three_thermodynamic_phases` (candidate lines 3411–3417 and
3693–3735), and the corresponding README claim.

The claimed result concerns independent boundary freezes at rate `p` on a
`5^L`-leaf tree. `BoundaryTree` contains deterministic Boolean patterns;
`happyTreeChannel_exact` identifies their individual channels. In contrast,
`happyBulkStep_homogeneous` proves one contraction of five identical mixtures,
and `happyRG_three_thermodynamic_phases` mentions only iterates of a real
polynomial. There is no Bernoulli product weight/distribution on those trees,
no equality identifying their averaged channel with those iterates, and no
channel-level limit theorem. Consequently the audited headline theorem does
not yet certify the advertised random-boundary result.

Independence is load-bearing: a law choosing the all-ticking tree with
probability `1-p` and the all-frozen tree with probability `p` has the same
one-leaf freeze marginals, but its average channel stays
`simplexChan (1-p) p` at every depth. At `p = 1/2`, it never tends to `D`.
This is a negative control for the needed product-law bridge, not a
counterexample to the stated i.i.d. conjecture. Even with independent leaves,
the scalar iterates describe averages, not the coefficient of each individual
pattern: at depth one and `p = 1/2`, the mean coefficients are
`(17/64, 17/64, 30/64)`, while individual patterns have tick coefficients only
`0`, `1/4`, or `1`.

Required end state:

1. Define the finite independent Bernoulli law on `BoundaryTree L` (explicit
   product weights suffice), with nonnegative weights summing to one for
   `0 ≤ p ≤ 1`.
2. Prove for every depth that the weighted sum of the actual
   `happyTreeChannel L T` equals
   `simplexChan (happyRG^[L] (1-p)) (happyRG^[L] p)`. Derive the factorization
   from the independent child-tree law and channel multilinearity; do not
   define the average by the desired scalar formula.
3. Transfer the existing scalar limits to this averaged channel or its
   normalized Choi matrix in a stated topology, covering the three open
   phases and the critical-boundary result already claimed. State explicitly
   that this is convergence of the ensemble average. No samplewise or
   almost-sure assertion is established by an average-channel theorem.
4. Audit these bridge/limit declarations and align README/module claims with
   their exact scope. Preserve the random-tree phase objective; do not close
   this drawer by removing it from the project.

Evidence to close: kernel-checked arbitrary-depth averaging and channel-limit
statements; the depth-one `p = 1/2` specialization; endpoint checks; and a
maintained correlated-law negative control showing why identical one-leaf
marginals alone do not establish the recurrence. Finite weighted sums are
sufficient; no general probability framework or new simulation is required.

# Review evidence and prose corrections

- `nu tasks.nu build`: passed (9074 jobs).
- `nu tasks.nu axioms`: passed, 163 declarations; 157 use only `propext`,
  `Classical.choice`, and `Quot.sound`, and six use no axioms.
- Inspected tensor-channel definitions, logical cleaning/covariance,
  Gaussian-integer syndrome witnesses and their complex bridges, simplex
  closure, deterministic recursion, reduced-state definitions, and monotone
  scalar convergence proofs. No `sorry`, `native_decide`, new axioms, or unsafe
  proof substitutions occur in the new module.
- Independent numerical comparison using the existing production encoder,
  recovery, and tensor-channel contraction: all 243 basis patterns agree with
  the formal formula (maximum normalized-Choi residual `1.10e-15`).
  Twenty-four nonhomogeneous simplex inputs agree within `6.94e-16`.
- Exhaustive counting gives 32 deterministic patterns, 141 depolarizing-collapse
  patterns, and 70 other patterns containing depolarizing sites (10 correctable
  one-site cases and 60 two-site cases). Corrected the erroneous `121` count
  and ambiguous `60` description in README and source comments. The universal
  theorem already covers all 141 cases; this was a prose error.
- Corrected README and module comments to distinguish the proved scalar flow
  from the outstanding random-tree/channel bridge. No definitions or proof
  terms were changed. Earlier quantum/radial numerical evidence remains
  applicable; Python production code is unchanged.
- Disposable numerical probe removed after use. The probe ran with an existing
  uv-managed NumPy environment after sandbox cache/network restrictions
  prevented a fresh `uv run` environment.
- Pre-commit gate: `nix flake check`. No version bump is needed for this review
  and documentation correction.

# Handoff

Work from `REVIEW.md` and complete D14. Rewrite this file as the next
READY FOR REVIEW submission, identifying the exact finalized candidate as
`change / commit` and mapping every drawer to its evidence. Follow the repo's
check and commit conventions and commit the submission before handing it back.
Merely replying in chat is not a submission.
