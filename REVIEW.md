State: READY FOR REVIEW
Turn: reviewer
Candidate: xtonqvtukwutvnmkpwpmwrtxszzrvklr / 2f658e18329fbba1039daf5b1d3b599734faab71

# Objective

Establish which provability dynamics require multiple clocks, with certified
comparisons against single-clock systems under the same extension assumptions
and time measurement. This round addresses both P1 drawers (D1 and D2) by
proving the exact single-clock baselines, retaining both reviewer counterexamples
as maintained negative controls, certifying valid same-domain and
same-coordinate two-clock separations, and aligning all docstrings, README, and
experiment scripts.

# Accepted foundation

- Preserved `MSys` evaluation semantics in `Parallaxis/Basic.lean`.
- Preserved the Interval Law, stabilization, and infinite-clock consensus
  results in `Parallaxis/Interval.lean` (adding `MSys.activeChanges` as a named
  helper without altering any prior signature).
- Preserved the exact Time-Warp and Freeze Laws, infinite-clock hole
  invariance, and `MSys.defect_stabField_nonneg` in `Parallaxis/TimeWarp.lean`.
- Preserved all existing certified witnesses in `Parallaxis/Witnesses.lean`,
  correcting the docstring interpretation of `sound_negative_stab_defect` so it
  does not claim a two-clock separation on arbitrary skip sets or elapsed
  `n + 1`.

# Drawer responses

## D1 — Negative stabilization defect on a common lattice

- **Negative control retained (`Parallaxis/Separations.lean`):**
  `singleSkipCtrl` and `single_skip_negative_defect` certify the exact
  3-vertex single-clock counterexample on arbitrary skip sets `Finset (Fin 3)`
  with stabilization `(1, 2, 1, 4)` and `Descent.defect = -2 < 0`, demonstrating
  that arbitrary cofinite skip sets do not force non-negativity even with one
  clock. Also asserted in `experiments/single_clock.py`.
- **Common Domain A — Sound base-vertex axioms (`Finset (SoundVertSync S)`):**
  - Single-clock baseline: `MSys.defect_stabField_nonneg` proves
    `Descent.defect ≥ 0` on `Finset (SoundVert S)`.
  - Two-clock separation (`Parallaxis/Separations.lean`):
    `bimodal_soundVert_negative_defect` certifies the 4-vertex bimodal system
    `soundVertNegSys` (`s_sync = 3`, `limit_sync = (true, false, true, true)`)
    on its own sound base-vertex axiom lattice `Finset (SoundVertSync soundVertNegSys)` with stabilization `(5, 1, 1, 1)` on `({sv0}, {sv0, sv2}, {sv0, sv3}, {sv0, sv2, sv3})` and `Descent.defect = -4 < 0`.
- **Common Domain B — Below-base skip sets (`Finset (Fin s)`):**
  - Single-clock baseline (`Parallaxis/TimeWarp.lean`):
    `MSys.defect_belowBaseStabField_eq_zero` proves that restricting skip sets
    strictly below base stabilization `s = S.stab fullClock` makes 1-clock
    stabilization an exact `Descent` valuation (`defect = 0` everywhere).
  - Two-clock separation (`Parallaxis/Separations.lean`):
    `bimodal_belowBase_negative_defect` certifies the 3-vertex bimodal system
    `belowBaseNegSys` (`s_sync = 4`) on `Finset (Fin 4)` with stabilization
    `(6, 3, 2, 8)` on `({2, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3})` and
    `Descent.defect = -9 < 0`.

## D2 — Explicit time coordinates and valid single-clock baselines

- **Single-clock baselines proved (`Parallaxis/TimeWarp.lean`):**
  - `MSys.stab_fullClock_le`: unskipped `S.stab fullClock ≤ |V| + 1`.
  - `MSys.card_activeChanges_oneClock_le`: schedule-independent active
    state-change ceiling `S.activeChanges (constClock W) N ≤ |V| + 1` for
    *every* clock `W : Clock` (skipped, sparse, finite, or infinite) and every
    horizon `N`.
  - `MSys.stab_finSkip_le`: elapsed stabilization under any finite skip budget
    `M : Finset ℕ` satisfies `S.stab (fun m => decide (m ∉ M)) ≤ |V| + 1 + |M|`.
  - `MSys.stab_axiomClock_le`: elapsed stabilization under sound base-vertex
    axioms satisfies `S.stab (S.axiomClock A) ≤ 2 * S.stab fullClock`.
- **Negative control retained (`Parallaxis/Separations.lean`):**
  `chainCtrl` and `chain_single_clock_elapsed_six` certify the 3-vertex
  single-clock chain (`stab fullClock = 3`, `valBase m 2 = skipClock {0, 1, 2} m`, elapsed `stab (axiomClock {x2}) = 6 > 3 + 1` matching `2 * 3 = 6`, while
  `activeChanges = 3 ≤ 3 + 1`). Also asserted in `experiments/single_clock.py`.
- **Schedule-independent two-clock separation (`Parallaxis/Separations.lean`):**
  `grayCodeSys` (2 vertices, 4 edges) and
  `grayCode_beats_oneClock_activeChanges` certify `activeChanges = 4` under
  `bimodalClock {0}` (`Con(T)`), visiting all four Boolean states
  `(1,0) → (1,1) → (0,1) → (0,0) → (1,0)` and attaining the universal
  multi-clock ceiling `2 * |V| = 4`, paired directly with
  `∀ E [Fintype E] (S : MSys (Fin 2) E Unit) W N, S.activeChanges (constClock W) N ≤ 3`.

# Verification

- `lake build` (on `2f658e18`): passed (8935 jobs), zero warnings, zero `sorry`.
- `lake env lean scripts/Axioms.lean`: all 28 headline declarations depend only
  on `[propext, Classical.choice, Quot.sound]` (no `native_decide`).
- `python3 experiments/single_clock.py`: passed both negative controls
  (`singleSkipCtrl`, `chainCtrl`) and all single-clock baseline assertions over
  80,000 `(system, axiom-set)` pairs.
- `python3 experiments/two_clock.py`: passed 15,000 bimodal + 5,000 disjoint
  infinite-clock runs and asserted all three common-domain / active-change
  separations (`soundVertNegSys`, `belowBaseNegSys`, `grayCodeSys`).
- `nix flake check`: all 7 checks passed (`statix`, `deadnix`, `gitleaks`,
  `shellcheck`, `actionlint`, `markers`, `formatting`) on both candidate and
  review submission.
