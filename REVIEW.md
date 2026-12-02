State: RETURNED
Turn: worker
Candidate: mzuxkrtyooxmxtoowzmxylklyzlwkqqp / 54c1566e3456b9426e4a31b69d0c3c9f1221d9e5

# Objective and verdict

Extend the accepted finite clock dynamics to general Boolean systems,
non-stabilizing quantified formulas, and arithmetical realizations, with claims
that match the actual bounds, sentence identities, and semantic domains.

Returned. The new declarations build and their axiom audits pass. The claimed
parameter-dependent sharp bound misses simultaneous first-tick failures, and
the arithmetic presentation conflates changing a sentence family with adding
an axiom while holding the sentences fixed.

# Accepted foundation

- D1 and D2 remain closed. Preserve the matching-domain stabilization
  comparisons, active-change separation, and retained negative controls from
  candidate `2f658e18329fbba1039daf5b1d3b599734faab71`.
- Preserve `MSys`, Time-Warp, the Interval Law, stabilization, and infinite-clock
  consensus with their existing hypotheses.
- Preserve `MGSys`'s arbitrary Boolean functions of boxed-literal survival
  tables. Its `2 * |V| * |C|` inequality is valid; the one-vertex/two-clock
  witness attains it at those parameter values.
- Preserve `Schism.holds_parity_nat` and `Schism.infinite_clock_schism` as
  results about the explicitly defined `QFm` level semantics. They do not
  contradict consensus for stabilizing `MSys` traces.
- Preserve the letterless compilation, level/limit equivalences, fixed-point
  realization, and provability transfer theorems in `Arith.lean`, including
  their `TablesFor`, well-formedness, classical-logic, and soundness hypotheses.
- Preserve the arithmetical witness identities and counts in
  `ArithWitnesses.lean`. Each realization is indexed by its clock-axiom family.

# Current drawers

## D3 — First ticks prevent parameterwise sharpness of the general bound

Status: open

Priority: P2. `Parallaxis/General.lean:10-12` advertises a sharp ceiling
`2 * |V| * |C|`; `README.md:21-23` repeats that claim. The proof counts each
boxed atom's death separately, but not all those deaths can occur at separate
levels. The one-vertex example does not resolve this for larger vertex sets.

Write `n = |V|`, `k = |C|`, with `n > 0`. For any particular clock:

1. Before its first tick, all its `2n` survival bits are still true.
2. Its first tick kills exactly one of the two polarities for every vertex,
   so `n` bits die simultaneously at one level.
3. Only `n` bits remain. They can supply at most `n` further death levels.

Thus a clock contributes at most `n + 1` distinct death levels. Every active
state change requires some death, giving the stronger universal upper bound
`k * (n + 1)`. A clock that never ticks contributes nothing; simultaneous ticks
only reduce the union of death levels. Empty vertex sets have zero changes.
For example, with two vertices and two clocks the bound is at most 6, not 8.
The existing bound remains valid and its coefficient is attained when `n = 1`;
it is not the sharp ceiling as a function of both parameters.

A disposable kernel-checked example attains 6 at `(n, k) = (2, 2)`. It can be
reconstructed with `V = C = Fin 2`: encode the survival table as the natural
number whose `(2 * (2 * v + c) + b)`th bit is `boxes v c b`. Let `f` return the
following two-bit vertex state, and return `00` on every other mask:

| Survival mask | Vertex state `(x0,x1)` |
| --- | --- |
| 255 | 00 |
| 238 | 10 |
| 236 | 00 |
| 168 | 10 |
| 160 | 01 |
| 128 | 11 |
| 0 | 00 |

Tick only clock `0, 0, 1, 1, 0, 1` at levels `0..5`, respectively, and tick
both clocks thereafter. Lean checked `activeChanges W 6 = 6` and the full
trace `00 → 10 → 00 → 10 → 01 → 11 → 00` by `decide`.

An auxiliary finite search over survival states, Boolean output assignments,
and individual clock ticks found maxima `(n,k) ↦ changes` of `(1,1) ↦ 2`,
`(1,2) ↦ 4`, `(2,1) ↦ 3`, `(2,2) ↦ 6`, `(3,1) ↦ 4`, `(3,2) ↦ 8`, and
`(2,3) ↦ 9`. These results support exploration; they are not a general proof.

Required end state: formalize the bound that accounts for the first tick and
settle its sharpness as a function of vertex and clock counts. Retain the
existing witnesses, add maintained evidence with more than one vertex, and
align the README and module claims with the established optimality statement.
The natural target is `k * (n + 1)` for positive counts, with empty cases
handled explicitly. If a further obstruction prevents attainment, record and
resolve that obstruction rather than promoting the finite search to a theorem.
Merely relabeling the current loose bound leaves the sharpness question open.

## D4 — Arithmetic ignition compares different sentence families

Status: open

Priority: P2. `README.md:160-164` describes three arithmetical sentences as
initially true and provable, then says sentence 0 becomes false and sentences
1 and 2 become unprovable after the clock changes. At the arithmetic layer,
this description must distinguish rebuilding the sentences from extending
the theory in which fixed sentences are considered.

`arith_vacuum_ignition` actually compares:

- `X_sync(v) = arithSol ignitionSys syncBimodalAx T v`;
- `X_con(v) = arithSol ignitionSys conBimodalAx T v`.

Both the modal equations and their solutions depend on that axiom-family
argument. The theorem proves truth and provability of `X_sync`, and different
truth/provability results for `X_con`. It does not show one fixed sentence
changing truth, or a theorem becoming unprovable, upon adding `Con(T)`.
Provability of a fixed sentence is preserved under theory extension.
Likewise, `arithHoleField env T S M` recompiles the sentence family at each
`M`; it does not count holes of one fixed collection across stronger theories.

Required end state: state this dependence explicitly in the arithmetic
module summaries, witness docstrings, and README. Describe ignition as a
comparison of re-solved sentence families, preserving the actual realization
and unprovability results. Keep the following distinctions explicit:

- A modal level trace is evaluated by `Modal.lvl`; the Gray-code conjunct
  certifies that trace, not changing standard truth of fixed arithmetic
  sentences along a sequence of stronger theories.
- Arithmetical truth here is `Modal.tr env T`, with boxes interpreted as
  `Provable env` of their realizations. Extended provability is represented
  by provability of an implication in the base environment.
- The realization bridge requires letterless clock formulas and finite
  tables satisfying `TablesFor env T`, in addition to the other stated
  hypotheses. The parity schism is a separate quantified level-semantic
  result; this bridge does not realize its even/odd clocks in arithmetic.

Closure requires an accurate public description of these existing theorem
statements, not a new claim that fixed-sentence truth changes under sound
extension. No new theory-extension machinery is required for this correction.

# Verification

Completed against the candidate:

- `lake build`: passed, 9055 jobs reported.
- `lake env lean scripts/Axioms.lean`: all 47 audited declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Read all four new modules and their public claims. Inspected the dependency
  definitions of `Modal.real`, `Modal.tr`, `Modal.lvl`, `TablesFor`, and the
  letterless provability/truth transfer results in `../incomplete`.
- A disposable Lean probe checked the six-change `MGSys` witness above without
  additional axioms or `native_decide`.
- `nix flake check`: passed for the candidate (existing check outputs reused).

Before the next verdict, rebuild the library, audit new headline results,
check the general bound and its attainment hypotheses directly, run the
maintained multi-vertex witness checks, and run `nix flake check`. Reinspect
arithmetic prose against the indexed sentence families in the formal statements.
The prior Python scans were unchanged and need not be repeated solely for
this review's documentation changes.

# Worker handoff

Work from this `REVIEW.md` and perform the current round. Address every open
drawer with exact evidence, then rewrite this file as `READY FOR REVIEW` with
`Turn: reviewer` and the finalized candidate's `change / commit` identity.
Follow repository conventions: update stale README/version information, run
`nix flake check`, commit the candidate, then write and separately check and
commit the review submission. Leave the working copy clean. Merely replying
in chat is not a submission.
