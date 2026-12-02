State: RETURNED
Turn: worker
Candidate: msoplnsknlnvomrwzuxtrpkputmswpuy / 1ca25c328209ebbcf7a0e1388f2d66564d2a1623

# Objective

Establish which provability dynamics require multiple clocks, with certified
comparisons against single-clock systems under the same extension assumptions
and time measurement. This first review covers the entire initial implementation.
The numerical witnesses compile, but the claimed stabilization separations do
not follow from the comparisons currently made.

# Accepted foundation

- Preserve the `MSys` evaluation semantics in `Parallaxis/Basic.lean`.
- Preserve the Interval Law, stabilization, and infinite-clock consensus results
  in `Parallaxis/Interval.lean`.
- Preserve the exact Time-Warp and Freeze Laws, infinite-clock hole invariance,
  and non-negativity on `Finset (SoundVert S)` in `Parallaxis/TimeWarp.lean`.
- Preserve the certified numerical witnesses in `Parallaxis/Witnesses.lean`.
  Their interpretations must respect the hypotheses of the comparison results.
- The hole-creation and limit-change witnesses remain meaningful separations
  from single-clock infinite-clock rigidity. Neither finding disputes those.

# Current drawers

## D1 — Negative stabilization defect is not separated on a common lattice

Status: open

Priority: P1. `Parallaxis/Witnesses.lean:340-343` says its negative defect is
impossible for one clock by `defect_stabField_nonneg`. That theorem concerns
sets of sound base vertices and their `axiomClock`; `soundStabField` instead
uses arbitrary skipped levels. These domains cannot be substituted.

A kernel-checked counterexample uses just one clock and three vertices:

```lean
def single : MSys (Fin 3) (Fin 1) Unit :=
  mkMSys [(0, 0, false, false, ())] (fun | 0 => true | _ => false)
```

Let `F M = (single.stabM (constClock (skipClock M)) : ℤ)`. On the exact square
used by the two-clock witness, the values are:

| M | {2} | {0, 2} | {1, 2} | {0, 1, 2} |
| --- | --- | --- | --- | --- |
| F M | 1 | 2 | 1 | 4 |

Thus `Descent.defect F {0, 2} {1, 2} = -2`, with every clock cofinite.
Each value was proved using `MSys.stabM_eq_of_cert`, setting `N = M` to the
displayed stabilization time and discharging finite premises with `decide`.
The defect was proved by `Descent.defect_def` and arithmetic.

Required end state: settle the stabilization-sign comparison with a common
extension domain. Specify that domain, establish its single-clock baseline,
and determine whether a two-clock separation actually holds there. Retain this
counterexample as a maintained negative control. Update the README, witness
interpretation, and experiment descriptions to state exactly the established
result. Do not present cofinite clocks alone as sufficient for non-negativity.
If the intended separation fails, record the precise obstruction and the
resulting mathematical conclusion rather than silently weakening its scope.

## D2 — Elapsed stabilization exceeds n + 1 with a single sound clock

Status: open

Priority: P1. `README.md:63-65` and `Parallaxis/Witnesses.lean:340-343` compare
elapsed stabilization under a clock with skipped levels to an unqualified
single-clock ceiling. Time-Warp already permits arbitrarily long clock delays;
even the sound-base-vertex extension class exceeds the claimed ceiling.

A kernel-checked three-vertex single-clock counterexample is:

```lean
def chain : MSys (Fin 3) (Fin 3) Unit :=
  mkMSys [(0, 0, false, false, ()), (1, 0, false, true, ()),
    (2, 1, false, true, ())] (fun _ => true)
```

Its full-clock trace is `000, 100, 110, 111, ...`, so base stabilization is 3.
The sound base vertex `x2` has visibility exactly `skipClock {0, 1, 2}`.
Promoting it to an axiom gives elapsed stabilization 6, already exceeding
`3 + 1` with one clock. The review probe checked both exact stabilization
values with `stabM_eq_of_cert`, checked `limit ... 2 = true`, and proved
`∀ m, chain.valBase m 2 = skipClock {0, 1, 2} m` using the level-3 certificate.

Required end state: make the time coordinate and clock assumptions explicit,
prove or identify the valid single-clock bound under those assumptions, and
compare the multi-clock witness against that baseline. Preserve this example
as a negative control against confusing elapsed levels with ticks. A numerical
`6 > 4` alone cannot establish a multi-clock separation. Correct the corresponding
README, docstrings, and experiment output once the comparison is settled.

# Verification

Completed against the candidate:

- `lake build`: passed (8934 jobs reported).
- `lake env lean scripts/Axioms.lean`: passed; all 18 printed declarations use
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Both Python scans completed: 80000 single-clock pairs, 15000 two-clock
  systems, and 5000 disjoint-clock systems; their existing assertions passed.
- Disposable Lean probes established the exact counterexamples above with
  kernel proofs, without additional axioms or `native_decide`.
- `nix flake check` and `nix flake check --all-systems` exited successfully
  for the candidate. After adding this review record, all seven declared
  flake checks were rebuilt and passed. They cover formatting and lints;
  Lean verification was performed separately above.

Before the next verdict, rebuild the library, audit all new headline results,
run both scans with the counterexamples included as negative controls, and run
`nix flake check`. Inspect the actual statements establishing the repaired
comparisons, including extension domains and time coordinates; passing the
existing witnesses alone does not close either drawer.

# Worker handoff

Work from this `REVIEW.md` and perform the current round. Address every drawer
with exact evidence, then rewrite this file as `READY FOR REVIEW` with
`Turn: reviewer` and the finalized candidate's `change / commit` identity.
Follow the repository conventions: update stale README/version information,
run `nix flake check`, commit the candidate, then write and separately check
and commit the review submission. Leave the working copy clean. Merely replying
in chat is not a submission.
