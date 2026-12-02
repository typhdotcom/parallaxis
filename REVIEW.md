State: COMPLETE
Turn: none
Candidate: ouwppypumtznlyromymvxnsssyxmxzwr / fe40082267803ea84e5aee20535401d9b0405ceb

# Objective and verdict

Accepted with the README precision corrections recorded below: the Heyting
extension separates constructive and classical observers even when their
entire consistency rulers agree. It proves the Interval Law on flat frames
and constructs ruler-locked frames with arbitrarily many truth changes.
No worker action remains for this round.

The candidate contains `Parallaxis/Heyting.lean`, its public import, the
independent Python experiment, and the added axiom audits. The reviewer’s
subsequent documentation commit corrects the presentation without changing
any definitions or proofs.

# Accepted foundation

- D1–D4 remain closed. Preserve the matching-domain stabilization comparisons
  and negative controls in `TimeWarp.lean`, `Witnesses.lean`, and
  `Separations.lean`, including the single-clock active-change bound.
- Preserve the original `MSys` Interval Law, Time-Warp, stabilization, and
  infinite-clock consensus under their existing hypotheses.
- `General.lean` owns the exact `MGSys` bound
  `if n = 0 then 0 else k * (n + 1)` and attainment for every natural `n, k`,
  including the empty cases and infinite clocks.
- `Schism.lean` proves parity and opposite infinite-clock verdicts in its
  quantified `QFm` level semantics. The letterless arithmetic bridge does not
  realize that sentence or its clocks.
- `Arith.lean` and `ArithWitnesses.lean` retain their letterless clock formulas,
  `TablesFor`, well-formedness, classical-logic, and soundness assumptions.
  Their sentence families are indexed by the clock-axiom assignment;
  `Modal.lvl`, `Modal.tr`, and implication-provability remain distinct.

# Accepted Heyting results and scope

`HFrame` combines a refinement partial order with transitive, well-founded
accessibility and both compatibility laws. Constructive boxes inspect all
accessible worlds; classical boxes inspect the maximal accessible worlds.
`HFm` is a closed bimodal language. Persistence, the observer implication,
classical DNE/LEM under the classical box, and both Löb principles are proved.
This is semantic validation of the listed principles, not a formalized full
proof calculus or an arithmetic realization theorem.

On finite frames, ruler lock is equivalent to equality of the two ranks at
every world. Matching each successor's constructive rank with a maximal
successor gives a sufficient condition. These results compare all ruler
lengths, not a finite experimental prefix.

`HSys.val` is defined by well-founded recursion, with the equations and
persistence proved. On `parallaxFrame5`, the rulers agree at every world and
length while the DNE witness separates the two boxes. The ignition theorem
compares the synchronized and bimodal equation systems: the synchronized
second vertex is true everywhere; the bimodal first vertex is true at `t`
and at all its classical successors but fails at a constructive successor,
and the second vertex fails at `t`.

For conjunctive `MSys` embedded into `HSys`, flatness makes boxed predicates
constant along refinement. Together with their monotonic behavior along
accessibility chains, this yields the interval/complement description and
at most two changes. The theorem covers every finite accessibility chain.

For every natural `N`, `sawtoothFrame N` has exact ruler lock and a chain with
`N` changes of the one-vertex equation `x ↔ ¬□_i x`. The proof includes the
parity trace and the change count, including `N = 0`. This establishes
unbounded finite oscillation across a family of frames; it does not claim
one infinite oscillating chain in a well-founded frame.

# Closed drawers

- D1, D2, D3, and D4 remain closed.

## D5 — Flatness is sufficient, not an iff characterization

Status: closed

The candidate README called flatness the “exact geometric wall.” Read as a
necessary-and-sufficient condition for the two-change bound, this is false.
Take worlds `r, a, c`, refinement consisting of identity and `r ≤ a`, and
accessibility consisting only of `r acc c`. This satisfies every frame axiom
and has equal constructive/classical ranks `(1, 0, 0)`. It is nonflat because
`a` drops `c`, yet every accessibility chain has at most one edge, so no
system can have more than one change on a chain.

The intended class-level separation is already proved: all flat frames obey
the bound, whereas the broader class admits unbounded finite oscillation.
An iff classification is unnecessary for that result. The reviewer corrected
the README to state this implication and existential separation explicitly.
The README also now describes the audited modal principles without claiming
formalization of a full soundness calculus. No proof repair was required.

# Verification

Independently run during this review:

- `lake build`: passed, 9056 jobs reported.
- `lake env lean scripts/Axioms.lean`: all 71 headline declarations audited;
  no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.
- `python3 experiments/heyting_parallax.py`: passed the five-world ruler,
  hole, and ignition checks and sawtooth traces for `N = 4, 6, 8`.
- A disposable Python probe constructed the D5 frame using the experiment's
  frame validator and verified ruler lock, failure of flatness, and height one.
- `nix flake check`: passed before candidate finalization; rerun for the
  review documentation before its commit.

The frame definitions, recursive semantics, rank characterization, witnesses,
interval proof, and universal sawtooth construction were inspected. The
universal claims rely on Lean proofs, not extrapolation from the Python runs.
Earlier unchanged Python scans were not rerun.

# Handoff

This round is COMPLETE. D1–D5 are closed. No worker action remains.
