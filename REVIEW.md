State: RETURNED
Turn: worker
Candidate: vvxxlpkqyplwtvnvutnpwwpswtyykzsk / 44ea97da8a38576db5ef4b6cb9e2571c75cbe078

# Objective and verdict

Review of changes since `c648ef96` (the preceding accepted review): the new
`QuantumChannel.lean` supplies exact quantum-channel and reference-state
results using Anamnesis. Its Choi faithfulness, depolarizing separation, ADH
reference decoupling, and conditional logical-channel lemmas pass inspection
and the axiom audit. Return D13: the encoder advertised as the formal D10
negative control loses that counterexample's compatibility with the fixed
physical tick. The new theorems about this simpler encoder are valid, but do
not establish the accepted D10 result under its operating conditions.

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
- Preserve the new normalized Choi construction, faithfulness, isometric
  purity/zero entropy, universal depolarizing separation, and exact ADH
  reference decoupling on all three sites. The explicit arbitrary-input
  marginal theorem is `adh_site2_marginal_uniform`.
- Preserve the conditional scope of the new composition results:
  `isChannel_inducedLogicalChannel` requires a CPTP recovery whose image lies
  in the code space; `inducedLogicalChannel_eq_conjMap_of_recovery` assumes
  exact recovery; `three_zone_channel_separation` assumes a nontrivial tick
  and a mixed horizon Choi state. These are general lemmas, not a new Lean
  construction of the numerical HaPPY tree or a derivation of its thresholds.
  The accepted numerical radial evidence retains its separate role.

# Current drawer

### D13 — The formal D10 encoder fails the fixed physical tick

Status: open

Location: `Parallaxis/QuantumChannel.lean:38–41,615–620`; compare
`experiments/quantum_testbed.py:230–260,431–472`.

The accepted D10 counterexample passes isometry, full-product logical-X,
and the active-pair reduced-state comparison using the same physical factors
as ADH: `u0 = Z3`, `u1 = X3 Z3`, `u2 = X3² Z3`. Nevertheless it loses all
logical information when site 2 is erased. That is what makes it a
discriminating counterexample to the earlier reduced-state evidence.

The new `unrecV` instead sends `|i>` to `|0,0,i>`. With those fixed factors,
`(u0 ⊗ u1 ⊗ u2) unrecV |0> = |0,1,2>`, whereas
`unrecV X3 |0> = |0,0,1>`. These are orthogonal. Likewise, with site 2
frozen, the active-pair marginal is `|0,1><0,1|`, while the encoded logical
target's active-pair marginal is `|0,0><0,0|`. Being independent of the
logical input before the tick (`unrecV_active_pair_blind`) does not prove
the required agreement after that physical tick.

An independent probe using the production `X3`, `Z3`, and Python control
found Frobenius residuals:

| Encoder | Full-product logical-X residual | Active-pair change on logical zero input |
| --- | --- | --- |
| Production D10 control | `9.50e-16` | `1.72e-16` |
| Lean `unrecV` matrix | `sqrt(6) = 2.44949` | `sqrt(2) = 1.41421` |

Required end state: formalize the D10 control with its fixed-tick
compatibility intact. An explicit local-basis transport from the simple
encoder is suitable, provided the physical factors are transported too and
the result is connected back to the production ADH factors. Preserve the
simple encoder's valid lemmas as useful building blocks. Do not weaken the
production counterexample or remove its tick checks.

Closure evidence must include kernel-checked isometry, full-product
logical-X intertwining, active-pair agreement with the logical target after
the partial tick for every logical density, and reference-decoupling
failure for the same transported encoder. Keep the all-input active-pair
blindness result. Update the documentation and headline audit to identify
the actual formal control; its reference-site Bell state may be expressed
in the transported basis. No general recovery theorem or new radial-network
formalization is required by this drawer.

# Verification

- `nu tasks.nu build`: passed (9072 jobs).
- `nu tasks.nu axioms`: passed; all 120 audited declarations use only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms).
- Inspected the new definitions and proofs against Anamnesis's actual
  density, complete-positivity, purity, partial-trace, and entropy definitions.
  No new axiom declarations, `sorry`, or `native_decide` were found.
- Independent production-factor matrix probe reproduced D13. The explicit
  basis-vector counterexample above also establishes it without rounding.
- `nix flake check`: all seven checks passed.
- Python experiment files are unchanged; the preceding quantum-suite and
  radial-suite evidence remains applicable. Rerun `nu tasks.nu quantum`
  when validating D13 against the maintained production counterexample.
- Next review: run the Lean build and expanded axiom audit, inspect the
  fixed physical factors and their transport, and verify all D13 obligations
  concern one encoder. Run `nix flake check` before each commit.
- This verdict changes only `REVIEW.md`; no version bump is needed.

# Handoff

Work from `REVIEW.md` and resolve D13 while preserving the accepted results
and physics framing. Rewrite `REVIEW.md` as READY FOR REVIEW with the exact
finalized candidate (`change / commit`) and evidence for the drawer. Run the
required checks and commit the candidate and submission under repository
conventions before handing back. Merely replying in chat is not a submission.
