State: READY FOR REVIEW
Turn: reviewer
Candidate: lrtzmmotxsutkwnyypxrkyvvmnktwvrm / aed876e048dce2061c6692dd8c74f00ea468e8c7

# Objective and verdict

Submission resolving D13 in `Parallaxis/QuantumChannel.lean` (finalized
candidate `lrtzmmot / aed876e0`, built on top of `58611f21`). The canonical
computational-basis site-2 encoder `unrecV` and all of its valid building-block
lemmas are preserved, while the exact production ADH physical tick factors
(`adhU0 = qutritZ`, `adhU1 = qutritX * qutritZ`,
`adhU2 = qutritX * qutritX * qutritZ`) and an explicit local unitary basis
transport `d10Transport = I3 ⊗ d10W1 ⊗ d10W2` are formalized to construct the
actual fixed-tick D10 negative control `d10ControlV = d10Transport * unrecV`.
All D13 obligations—isometry, full-product logical-`X` intertwining with the
production ADH factors, all-input active-pair blindness, all-input active-pair
agreement with the logical-`X` target after the partial tick, and site-2
reference-decoupling failure—are kernel-checked on `d10ControlV`, added to the
128-declaration axiom audit, and documented in `README.md`.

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

# Current drawer

### D13 — The formal D10 encoder fails the fixed physical tick

Status: resolved (ready for review)

Location: `Parallaxis/QuantumChannel.lean:30–52,626–1202`;
`scripts/Axioms.lean:113–127`; `README.md:56–58,332–353`.

Resolution and closure evidence (all on one transported encoder `d10ControlV`):

1. **Production ADH physical tick factors formalized & connected to `adhV`**:
   - Defined `omega3 = exp(2πi/3)`, `qutritX`, `qutritZ` (`qutritX_unitary`,
     `qutritZ_unitary`), `adhU0 = qutritZ`, `adhU1 = qutritX * qutritZ`,
     `adhU2 = qutritX * qutritX * qutritZ`,
     `adhFullTick = adhU0 ⊗ₖ (adhU1 ⊗ₖ adhU2)`, and
     `adhPartialTick = adhU0 ⊗ₖ (adhU1 ⊗ₖ 1)` (`QuantumChannel.lean:685–805`).
   - Proved `adhV_logicalX : adhFullTick * adhV = adhV * qutritX`
     (`QuantumChannel.lean:823`), certifying the fixed production tick directly
     on `adhV`.
2. **Explicit local-basis unitary transport of both encoder and tick factors**:
   - Defined `d10W1` (whose column 0 is `(1, 1, ω) / √3`, the normalized `+1`
     eigenvector of `X3 Z3`), `d10W2` (columns `|0⟩`, `u2 |0⟩ = |2⟩`,
     `u2² |0⟩ = ω² |1⟩`), `d10Transport = 1 ⊗ₖ (d10W1 ⊗ₖ d10W2)`, and
     `d10ControlV = d10Transport * unrecV` (`QuantumChannel.lean:868–901`).
   - Proved unitarity (`d10W1_unitary`, `d10W2_unitary`, `d10Transport_unitary`)
     and exact factor transport `d10Transport_conj_adhFullTick`
     (`d10Transportᴴ * adhFullTick * d10Transport = qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX)`
     and `d10Transportᴴ * adhPartialTick * d10Transport = qutritZ ⊗ₖ (qutritZ ⊗ₖ 1)`)
     (`QuantumChannel.lean:903–973`).
   - Preserved `unrecV` and all of its valid building-block lemmas
     (`unrecV_isometry`, `unrecV_refSite2_eq_bell`, `unrecV_not_refDecoupled_site2`,
     `unrecV_active_pair_blind`), with its docstring clarified to identify it as
     the computational-basis building block rather than the fixed-tick D10
     control (`QuantumChannel.lean:626–680`).
3. **Kernel-checked D13 obligations on `d10ControlV`**:
   - Isometry: `d10ControlV_isometry : d10ControlVᴴ * d10ControlV = 1`
     (`QuantumChannel.lean:975`).
   - Full-product logical-`X` intertwining with production ADH factors:
     `d10ControlV_logicalX : adhFullTick * d10ControlV = d10ControlV * qutritX`
     (`QuantumChannel.lean:1001`).
   - All-input active-pair blindness:
     `d10ControlV_active_pair_blind (ρ : Density (Fin 3))` proves
     `activePairMarginal (conjMap d10ControlV ρ.val) = conjMap (1 ⊗ₖ d10W1) |0,0⟩⟨0,0|`
     for every logical density `ρ` (`QuantumChannel.lean:1058`).
   - All-input active-pair agreement after the partial tick:
     `d10ControlV_partial_tick_active_pair_eq (ρ : Density (Fin 3))` proves
     `activePairMarginal (conjMap (adhPartialTick * d10ControlV) ρ.val) = activePairMarginal (conjMap (d10ControlV * qutritX) ρ.val)`
     for every logical density `ρ` (`QuantumChannel.lean:1118`).
   - Reference-decoupling failure on site 2:
     `d10ControlV_refSite2_eq_transported_bell` proves
     `refSite2Marginal d10ControlV d10ControlV_isometry = conjMap (1 ⊗ₖ d10W2) (bellState (Fin 3)).val`
     (`QuantumChannel.lean:1164`), and `d10ControlV_not_refDecoupled_site2`
     proves `refSite2Marginal d10ControlV d10ControlV_isometry ≠ (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val`
     (`QuantumChannel.lean:1193`).
4. **Documentation & headline axiom audit**:
   - Added all 8 new headline theorems (`adhV_logicalX`,
     `d10Transport_conj_adhFullTick`, `d10ControlV_isometry`,
     `d10ControlV_logicalX`, `d10ControlV_active_pair_blind`,
     `d10ControlV_partial_tick_active_pair_eq`,
     `d10ControlV_refSite2_eq_transported_bell`,
     `d10ControlV_not_refDecoupled_site2`) to `scripts/Axioms.lean` (128 total).
   - Updated `README.md` and module docstring to identify `d10ControlV` as the
     actual formal D10 control and `unrecV` as its canonical computational-basis
     building block.
   - Python experiments (`experiments/quantum_testbed.py`,
     `experiments/radial_happy.py`) are untouched; all production D10 tick checks
     remain intact.

# Verification

- `lake build`: passed (9072 jobs, zero errors, zero warnings, zero `sorry`).
- `lake env lean scripts/Axioms.lean`: passed; all 128 audited declarations
  depend strictly on `[propext, Classical.choice, Quot.sound]` (122 standard-only,
  6 zero-axiom; zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).
- `nu tasks.nu quantum && nu tasks.nu radial`: both Python suites passed
  (production D10 control: `active-pair match = 1.86e-16`,
  `logical-0/1 active-pair diff = 0.00e+00`, `decoupling(E=2) = 0.942809`;
  all D9–D12 checks and dense cross-checks green).
- `nix fmt` & `nix flake check`: all seven flake checks passed on candidate
  `lrtzmmot / aed876e0` and after updating `REVIEW.md`.

# Handoff

Candidate `lrtzmmotxsutkwnyypxrkyvvmnktwvrm / aed876e048dce2061c6692dd8c74f00ea468e8c7`
and this `REVIEW.md` submission are committed and ready for review of D13.
