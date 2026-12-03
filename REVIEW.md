State: READY FOR REVIEW
Turn: reviewer
Candidate: xrtvuwznkylklxpnvvzsnzpvyxtunuok / 03e6da8d09d488406de78bda81c8613285100ebb

# Objective and verdict

Submission resolving D14 in `Parallaxis/QuantumRadial.lean` (finalized candidate
`xrtvuwzn / 03e6da8d`, built on top of `27441db9`). Adds Section 4
(`BernoulliEnsemble`) defining the explicit finite independent Bernoulli(`p`)
product law `bernoulliTreeWeight` on `BoundaryTree L`, defining the
ensemble-averaged channel `iidHappyTreeChannel p L` directly as the finite
weighted sum of `happyTreeChannel L T`, deriving the exact factorization
`iidHappyTreeChannel p (L + 1) = happyBulkStep (fun _ => iidHappyTreeChannel p L)`
from product independence and channel multilinearity (`happyBulkStep_sum_smul`),
identifying `iidHappyTreeChannel p L = simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)`
at every depth `L`, and transferring the scalar RG limits to **ensemble-average**
channel-application and normalized Choi-matrix convergence in the canonical
finite-dimensional product (entrywise) topology across all three open phases and
the stationary critical boundary `p = 1 - √(2/3)`. Also certifies the depth-1
`p = 1/2` ensemble mean `(17/64, 17/64, 30/64)` against individual depth-1
realizations (`{0, 1/4, 1}`), the exact endpoints `p = 0, 1`, and a maintained
globally correlated negative control (`corrHappyTreeChannel`) having identical
one-leaf freeze marginals `p` at every leaf while remaining fixed at
`simplexChan (1 - p) p` for all `L` and failing to converge to `depolChannel Bool`
at `p = 1/2`. All 10 new bridge/limit/control declarations are audited in
`scripts/Axioms.lean` (173 total) and documented with exact ensemble-average
scope in `README.md` and the module docstring.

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

D1–D13 remain closed.

# Current drawer

### D14 — Scalar RG limits are not yet linked to the i.i.d. tree channel

Status: resolved (ready for review)

Location: `Parallaxis/QuantumRadial.lean:40–72,3818–4342`;
`scripts/Axioms.lean:166–175`; `README.md:56–58,418–453`.

Resolution and closure evidence:

1. **Finite independent Bernoulli product law on `BoundaryTree L`**:
   - Defined canonical `DecidableEq` and `Fintype` instances on `BoundaryTree L`,
     leaf lookup `leafAt` (`QuantumRadial.lean:3838`), and the recursive product
     weight `bernoulliTreeWeight` (`QuantumRadial.lean:3845`).
   - Proved nonnegativity `bernoulliTreeWeight_nonneg` for `0 ≤ p ≤ 1`
     (`QuantumRadial.lean:3851`), normalization `bernoulliTreeWeight_sum_one`
     (`QuantumRadial.lean:3858`), and exact one-leaf freeze marginal `p` at
     every leaf address `addr : Fin L → Fin 5` via
     `bernoulliTreeWeight_leaf_marginal` (`QuantumRadial.lean:3871`).
2. **Ensemble-averaged channel factorization derived from independence and
   multilinearity**:
   - Defined `iidHappyTreeChannel p L` directly as the finite weighted sum
     `∑ T : BoundaryTree L, (bernoulliTreeWeight p L T : ℂ) • happyTreeChannel L T`
     (`QuantumRadial.lean:3911`), not by the scalar formula.
   - Derived `iidHappyTreeChannel_succ : iidHappyTreeChannel p (L + 1) = happyBulkStep (fun _ => iidHappyTreeChannel p L)`
     directly from product independence and 5-linearity (`happyBulkStep_sum_smul`)
     (`QuantumRadial.lean:3919`).
   - Proved `iidHappyTreeChannel_eq_simplexChan : iidHappyTreeChannel p L = simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)`
     for every depth `L : ℕ` (`QuantumRadial.lean:3933`), together with simplex
     invariance (`happyRG_iter_in_simplex`, line `3948`), CPTP closure
     (`isChannel_iidHappyTreeChannel`, line `3963`), and `I/2`-preservation
     (`iidHappyTreeChannel_preserves_uniform`, line `3970`).
3. **Ensemble-average channel & normalized Choi-matrix convergence**:
   - Proved `iidHappyTreeChannel_three_thermodynamic_phases`
     (`QuantumRadial.lean:4031`), transferring the scalar RG limits to
     **ensemble-average** channel-application (`∀ X, iidHappyTreeChannel p L X → Φ_lim X`)
     and normalized Choi-matrix convergence in the canonical finite-dimensional
     product (entrywise) topology on `Matrix Bool Bool ℂ` and
     `Matrix (Bool × Bool) (Bool × Bool) ℂ` across all three open phases
     (`0 ≤ p < 1 - √(2/3) ↦ conjMap cliffordK`,
     `1 - √(2/3) < p < √(2/3) ↦ depolChannel Bool` / `Density.uniform (Bool × Bool)`
     with width `2√(2/3) - 1 > 3/5`, `√(2/3) < p ≤ 1 ↦ conjMap 1`) and the
     stationary critical boundary `p = 1 - √(2/3) ↦ simplexChan (√(2/3)) 0`
     (with `∀ L, happyRG^[L] (1 - p_c) = √(2/3)` and strictly non-pure limiting
     Choi state).
   - Explicitly stated in the theorem docstring, module header, and `README.md`
     that these limits govern the **ensemble average** `iidHappyTreeChannel p L`
     only; no samplewise or almost-sure convergence for individual trees is
     claimed.
4. **Depth-1 `p = 1/2` specialization, endpoints, and maintained correlated-law
   negative control**:
   - `iidHappyTreeChannel_depth1_half` (`QuantumRadial.lean:4134`): proves
     `iidHappyTreeChannel (1/2) 1 = simplexChan (17/64) (17/64)` (depolarizing
     weight `30/64`) while proving every deterministic `T : BoundaryTree 1` has
     `treeTickCoeff 1 T ∈ {0, 1/4, 1}` and hence `treeTickCoeff 1 T ≠ 17/64`.
   - `iidHappyTreeChannel_endpoints` (`QuantumRadial.lean:4164`): proves
     `iidHappyTreeChannel 0 L = conjMap cliffordK` and
     `iidHappyTreeChannel 1 L = conjMap 1` at every depth `L : ℕ`.
   - `correlatedTree_negative_control` (`QuantumRadial.lean:4250`): defines the
     globally correlated law `corrTreeWeight` assigning weight `p` to
     `allFreezeTree L` and `1 - p` to `allTickTree L`, proving it is a valid
     distribution on `BoundaryTree L`, has the **exact same one-leaf freeze
     marginal `p`** at every leaf address `addr : Fin L → Fin 5`, keeps
     `corrHappyTreeChannel p L = simplexChan (1 - p) p` constant at every depth
     `L`, differs from `depolChannel Bool` at every `L` and from
     `iidHappyTreeChannel (1/2) 1` at depth `1`, and fails to converge to
     `depolChannel Bool` at `p = 1/2`.
5. **Axiom audit and documentation alignment**:
   - Added all 10 new declarations (`bernoulliTreeWeight_nonneg`,
     `bernoulliTreeWeight_sum_one`, `bernoulliTreeWeight_leaf_marginal`,
     `iidHappyTreeChannel_succ`, `iidHappyTreeChannel_eq_simplexChan`,
     `isChannel_iidHappyTreeChannel`,
     `iidHappyTreeChannel_three_thermodynamic_phases`,
     `iidHappyTreeChannel_depth1_half`, `iidHappyTreeChannel_endpoints`,
     `correlatedTree_negative_control`) to `scripts/Axioms.lean` (173 total).
   - Updated `README.md` and the `Parallaxis/QuantumRadial.lean` header to state
     the exact ensemble-average scope while preserving the reviewer's 243-pattern
     count (`32 + 141 + 70`).

# Verification

- `lake build`: passed (9074 jobs, zero errors, zero warnings, zero `sorry`).
- `lake env lean scripts/Axioms.lean`: passed; all 173 audited declarations
  depend strictly on `[propext, Classical.choice, Quot.sound]` (167 standard-only,
  6 zero-axiom; zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).
- `nix fmt` & `nix flake check`: all seven flake checks (`formatting`,
  `markers`, `statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`) passed
  on candidate `xrtvuwzn / 03e6da8d` and after updating `REVIEW.md`.

# Handoff

Candidate `xrtvuwznkylklxpnvvzsnzpvyxtunuok / 03e6da8d09d488406de78bda81c8613285100ebb`
and this `REVIEW.md` submission are committed and ready for review of D14.
