State: COMPLETE
Turn: none
Candidate: xtonqvtukwutvnmkpwpmwrtxszzrvklr / 2f658e18329fbba1039daf5b1d3b599734faab71

# Objective and verdict

Accepted: the single-clock and multi-clock stabilization comparisons now use
matching extension domains and explicit time coordinates. Both returned findings
are closed. No worker action remains for this review round.

The accepted implementation is the candidate above, submitted by
`spmnwnyp / 186559df`. The review covered its new proofs, witness definitions,
experiment changes, and public interpretations, not only its build results.

# Accepted foundation

- `Parallaxis/Basic.lean` retains the `MSys` evaluation semantics.
- `Parallaxis/Interval.lean` retains the Interval Law, eventual stabilization,
  and infinite-clock consensus. `activeChanges` counts levels at which at
  least one vertex changes, excluding idle levels.
- `Parallaxis/TimeWarp.lean` retains Time-Warp, infinite-clock hole invariance,
  and the Freeze Laws. Its stabilization claims distinguish arbitrary clocks,
  sound base-vertex axiom sets, and skips strictly below base stabilization.
- `Parallaxis/Witnesses.lean` retains the original certified numerical
  witnesses. Its arbitrary-skip negative stabilization defect is no longer
  presented as a separation from one clock.
- `Parallaxis/Separations.lean` owns the retained counterexamples and the
  comparisons that close this round. `README.md` describes the resulting
  capabilities and their assumptions.

# Closed drawers

## D1 — Stabilization defect on matching extension domains

Status: closed

`single_skip_negative_defect` preserves the one-clock counterexample with
stabilization `(1, 2, 1, 4)` and defect `-2` on arbitrary skip sets. Cofiniteness
alone is therefore not used to claim non-negativity.

Two valid comparisons now establish the intended separation:

- Sound base-vertex axioms: `syncAxiomClock` uses the synchronized base truth
  values of vertices certified true in its limit, matching the construction
  of `axiomClock`. `bimodal_soundVert_negative_defect` proves stabilization
  `(5, 1, 1, 1)` and defect `-4` for sets of those vertices, whereas
  `MSys.defect_stabField_nonneg` establishes the single-clock baseline `≥ 0`.
- Skips strictly below base stabilization: `MSys.defect_belowBaseStabField_eq_zero`
  proves the single-clock field is a valuation. The statement of
  `bimodal_belowBase_negative_defect` certifies synchronized base stabilization
  `4` together with a square in `Finset (Fin 4)` having stabilization
  `(6, 3, 2, 8)` and defect `-9`. The restriction is thus tied to the witness's
  actual base stabilization.

The clock identities, soundness witnesses, lattice intersections/unions, and
exact stabilization certificates were inspected. These results address the
original domain mismatch without discarding its counterexample.

## D2 — Separate elapsed time from active state changes

Status: closed

`chain_single_clock_elapsed_six` retains the sound-axiom counterexample:
base stabilization `3`, elapsed stabilization `6`, and only `3` active changes.
The elapsed bounds now state their clock assumptions:

- `MSys.stab_fullClock_le`: unskipped stabilization `≤ |V| + 1`.
- `MSys.stab_finSkip_le`: finite skip budget gives elapsed stabilization
  `≤ |V| + 1 + |M|`.
- `MSys.stab_axiomClock_le`: sound base-vertex axioms give elapsed stabilization
  `≤ 2 * stab fullClock`.

`MSys.card_activeChanges_oneClock_le` proves `activeChanges ≤ |V| + 1` for
all single-clock schedules, including bounded clocks. Its proof injects active
levels into base tick counts below stabilization; the base bound follows from
the first-flip argument, rather than assuming a bound on elapsed skipped time.

`grayCode_beats_oneClock_activeChanges` directly pairs a two-vertex bimodal
witness with `4` active changes against a universally quantified single-clock
bound of `3` on the same vertex type and the same observable. Its exact
stabilization certificate and the universal `2 * |V|` cap also establish that
this witness attains the multi-clock ceiling. The README and experiment output
now make this comparison instead of treating elapsed `6 > 4` as a separation.

# Verification

Independently rerun during this review:

- `lake build`: passed, 8935 jobs reported.
- `lake env lean scripts/Axioms.lean`: all 28 audited declarations depend only
  on `propext`, `Classical.choice`, and `Quot.sound`.
- `python3 experiments/single_clock.py`: both maintained negative controls
  and the assertions over 80000 system/axiom-set pairs passed.
- `python3 experiments/two_clock.py`: assertions over 15000 bimodal systems,
  5000 disjoint-clock systems, and all three new separation witnesses passed.

The Lean statements establish the universal baselines; the finite scans are
additional checks of their sampled instances. The repository commit check is
`nix flake check`, which covers formatting and lints separately from Lean.

# Handoff

This round is COMPLETE. D1 and D2 are closed; no worker action remains.
