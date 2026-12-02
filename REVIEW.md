State: COMPLETE
Turn: none
Candidate: pmzvyvwzxksyyxvlrwkoxqwrkqwtsqql / 89f701cef17e52be6bf03e3bd7c8bdc86566cefe

# Objective and verdict

Accepted: the general Boolean clock systems now have a proved exact bound
with attainment for every vertex/clock count, and the arithmetic presentation
matches the indexed sentence families and semantic domains in its theorems.
D3 and D4 are closed. No worker action remains for this round.

The candidate above was submitted by `ututknxq / 67c2c75d`. This review inspected
the first-tick argument, the general attainment construction and its boundary
cases, the maintained finite witnesses, and the arithmetic documentation changes.

# Accepted foundation

- D1 and D2 remain closed. Preserve the matching-domain stabilization
  comparisons, active-change separation, and retained negative controls in
  `TimeWarp.lean`, `Witnesses.lean`, and `Separations.lean`.
- Preserve `MSys`, Time-Warp, the Interval Law, stabilization, and infinite-clock
  consensus with their existing hypotheses.
- `General.lean` owns `MGSys`, its exact bound, and its general attainment
  construction. The original per-box inequality and concrete witnesses remain
  valid special results.
- `Schism.lean` establishes parity and opposite infinite-clock verdicts in its
  explicitly defined quantified `QFm` level semantics. The letterless arithmetic
  bridge does not realize that parity sentence or its even/odd clocks.
- `Arith.lean` and `ArithWitnesses.lean` preserve the realization and transfer
  theorems with their letterless clock formulas, `TablesFor`, well-formedness,
  classical-logic, and soundness assumptions. The realized equations and
  solutions are indexed by the chosen clock-axiom family.
- `README.md` and the module docstrings describe the accepted results and their
  scope. The arithmetic theorem statements were preserved during this round.

# Closed drawers

## D3 — Exact general bound and parameterwise attainment

Status: closed

`MGSys.card_activeChanges_le_clock_mul_succ` accounts for simultaneous deaths
at each clock's first tick. After that tick, only one polarity per vertex can
supply a new death, giving at most `|V| + 1` death levels per clock. Every active
state change requires a death. `card_activeChanges_le_sharp` combines this
argument with the empty-vertex case:

```text
sharpBound n k = if n = 0 then 0 else k * (n + 1)
```

The empty-clock case is also proved. The old `2 * |V| * |C|` inequality is
retained as a corollary, with its weaker parameter dependence documented.

`mgsys_attains_sharp_bound` establishes attainment for all natural `n, k`,
including zero, at every horizon at least `sharpBound n k`. Its explicit
`sharpClock` schedules consecutive blocks of `n + 1` ticks, one block per
clock, then ticks all clocks forever; the theorem includes infinitude of every
clock. `sharpMGSys` reads the survival table to select the current clock and
remaining vertex, without access to the external level counter.

The proof establishes the survival-table invariant, derives the successive
vertex states, proves a change at every level below the bound, and proves
constant false values thereafter. Each positive-size block follows the
all-false state through the single-true-vertex states and back to all false,
providing exactly `n + 1` changes. Consequently this is general sharpness,
not extrapolation from finite examples.

The maintained `decide` witnesses independently check six changes on two
vertices/two clocks, including the full trace, and eight changes on three
vertices/two clocks. The original one-vertex witnesses remain intact.

## D4 — Indexed arithmetic families and semantic boundaries

Status: closed

The README, arithmetic module summaries, and witness docstrings now explicitly
compare `arithSol ignitionSys syncBimodalAx T` with the separately compiled
`arithSol ignitionSys conBimodalAx T`. They preserve the actual truth and
unprovability conclusions without claiming that extending a theory changes
one fixed sentence's truth or destroys its provability.

The hole-field documentation states that each skip set recompiles its own
sentence family. The Gray-code result is described as a `Modal.lvl` trace;
arithmetical truth is identified as `Modal.tr env T`, and extended provability
as base-environment provability of the corresponding implication. The finite
`TablesFor` requirement and the separation from quantified schism are explicit.
These clarifications match the unchanged formal statements.

# Verification

Independently rerun during this review:

- `lake build`: passed, 9055 jobs reported.
- `lake env lean scripts/Axioms.lean`: all 54 audited declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`, including the exact upper
  bound, general attainment, empty cases, and both new finite witnesses.

The source and proofs for the full general construction were inspected; the
universal result does not rely on the earlier finite search. Existing Python
scans were unchanged and were not rerun. The required commit check is
`nix flake check`, covering formatting and lints separately from Lean.

# Handoff

This round is COMPLETE. D1, D2, D3, and D4 are closed. No worker action remains.
