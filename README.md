# parallaxis

Multi-clock provability dynamics and `Descent` defects over theory extensions,
in Lean 4 (`v4.34.1`, importing `../descent`).

A self-referential sentence system (`Holes.Sys`) evaluated under one provability
clock $\\square_A$ obeys an exact Mostowski-collapse time-warp law: infinite
extensions preserve limits and holes identically, sound base-vertex extensions
have non-negative stabilization `Descent` defect, below-base skip sets have zero
stabilization defect, and intrinsic active state-change levels are capped at
$|V| + 1$ for *every* clock $W$. Adding a second, desynchronized provability
clock breaks every one of those single-clock laws on the exact same domains and
coordinates—igniting holes out of a dead vacuum, producing negative
stabilization defects on both sound base-vertex and below-base skip lattices,
and exceeding the universal single-clock active-change ceiling $|V| + 1$—while
still preserving both the per-vertex Interval Law ($\\le 2$ flips per vertex,
$\\le 2|V|$ active changes globally) and consensus between disjoint infinite
clocks.

## Lean (`Parallaxis`)

All five modules build cleanly with zero `sorry` and zero `native_decide`; all
28 headline theorems audit to `[propext, Classical.choice, Quot.sound]` via
`nu tasks.nu axioms` (`scripts/Axioms.lean`).

- `Parallaxis/Basic.lean`: `Clock := ℕ → Bool`, multi-clock systems `MSys V E C`
  (generalizing `Holes.Sys` by tagging each edge with a clock `clk : E → C`),
  structurally recursive edge-survival evaluation `boxesAt` / `evalAt` / `val`,
  `lit`, `boxAt`, `boxesAt_eq_true_iff`, and cumulative tick count `ticks`.
- `Parallaxis/Interval.lean`:
  - `MSys.val_eq_interval`: **Multi-Clock Interval Law**—for arbitrary clock
    families `W : C → Clock`, every vertex trace is `ν v ^^ (lo W v ≤ n ∧ n < hi W v)`.
  - `MSys.card_changes_le_two`: every vertex flips at most twice on any horizon.
  - `MSys.activeChanges` and `MSys.card_activeChanges_le_two_mul`: total active
    state-change levels across all `|V|` vertices is at most `2 * |V|`,
    independent of clock count or idle clock stalls.
  - `MSys.eventually_eq_limit`: every finite multi-clock `MSys` stabilizes to
    `S.limit W v`.
  - `MSys.infinite_clock_consensus` and `MSys.opposite_verdicts_forces_bounded`:
    no two infinite clocks—even completely disjoint ones—can render opposite
    provability verdicts on any vertex; opposite verdicts force the dissenting
    clock to be bounded inside the finite pre-limit transient region.
- `Parallaxis/TimeWarp.lean`:
  - `MSys.val_timeWarp`: **Exact Time-Warp Theorem**—for every single-clock
    system and every clock `W` (infinite or finite),
    `S.val1 W n v = S.valBase (ticks W n) v`.
  - `MSys.limit_eq_of_isInfinite`, `MSys.provable_iff_of_isInfinite`,
    `MSys.isHole_iff_of_isInfinite`, `MSys.holeCount_eq_of_isInfinite`:
    **Sound Pacman Rigidity**—infinite extensions preserve limits, provability,
    and every hole identically.
  - `MSys.stab_eq_add_missing`: for `0 < s = stab S fullClock` and `W` active
    from `s` onward, `stab S W = s + |M_W|`.
  - **Single-clock defect baselines**:
    - `MSys.defect_stabField_eq` and `MSys.defect_stabField_nonneg`: on sound
      base-vertex axioms `Finset (SoundVert S)`,
      `Descent.defect S.stabField A B = |M_A ∩ M_B| - |M_{A ∩ B}| ≥ 0`.
    - `MSys.defect_belowBaseStabField_eq_zero`: on below-base skip sets
      `Finset (Fin (S.stab fullClock))`, `Descent.defect S.belowBaseStabField A B = 0`
      identically (an exact valuation).
  - **Single-clock time baselines**:
    - `MSys.stab_fullClock_le`: unskipped `S.stab fullClock ≤ |V| + 1`.
    - `MSys.card_activeChanges_oneClock_le`: for *every* clock `W` (skipped,
      sparse, finite, or infinite), `S.activeChanges (constClock W) N ≤ |V| + 1`.
    - `MSys.stab_finSkip_le`: under finite skip budget `M : Finset ℕ`, elapsed
      stabilization satisfies `S.stab (fun m => decide (m ∉ M)) ≤ |V| + 1 + |M|`.
    - `MSys.stab_axiomClock_le`: under sound base-vertex axioms, elapsed
      stabilization satisfies `S.stab (S.axiomClock A) ≤ 2 * S.stab fullClock`.
  - `MSys.val1_freeze_of_bounded`, `MSys.limit_freeze_of_bounded`,
    `MSys.isHole_iff_of_bounded_ge_stab`: **Finite-Clock Freeze Law**—bounded
    clocks freeze permanently at snapshot `ticks W N`, and can alter holes only
    when starved strictly below `stab S fullClock`.
- `Parallaxis/Witnesses.lean`: certified finite witnesses wired directly to
  `MSys` and `Descent.defect` via `MSys.val_const_from`:
  - `ignition_base_dead` and `ignition_conT_fires`: 3-vertex **Vacuum Ignition**
    (`M = ∅` has `stab = 0, holes = 0, limit 0 = true`; `M = {0}` / `Con(T)`
    ignites to `stab = 4, holes = 2, limit 0 = false`).
  - `sound_hole_catalysis`: 3-vertex **100% Sound Hole Catalysis**
    (`holes = (0, 3, 0, 0)`, `Descent.defect = 3`).
  - `sound_hole_rebound`: 3-vertex **100% Sound Hole Rebound**
    (`holes = (3, 1, 1, 3)`, `Descent.defect = -4`).
  - `sound_negative_stab_defect`: 3-vertex bimodal witness on arbitrary skip
    sets `Finset (Fin 3)` (`stab = (4, 3, 2, 6)`, `Descent.defect = -5`; see
    `Parallaxis.Separations` for the single-clock negative controls on arbitrary
    skips and elapsed time, and the valid common-domain separations).
  - `finite_clock_catalysis`: 4-vertex **1-Clock Finite-Clock Catalysis**
    (`x0` true-in-limit, `x3` false-in-limit, `{0, 3}` consistent on `{0, 1}`,
    `holes = (1, 1, 1, 0)`, `Descent.defect = 1`).
- `Parallaxis/Separations.lean`: single-clock negative controls paired with
  apples-to-apples two-clock separations:
  - `single_skip_negative_defect` (**D1 negative control**): a 1-clock 3-vertex
    system (`singleSkipCtrl`) on arbitrary skip sets `Finset (Fin 3)` already
    takes `(1, 2, 1, 4)` with `Descent.defect = -2 < 0`.
  - `bimodal_soundVert_negative_defect` (**D1 separation A**): on the common
    sound base-vertex domain `Finset (SoundVertSync S)` where 1-clock satisfies
    `defect ≥ 0`, `soundVertNegSys` (4 vertices, `s_sync = 3`) takes `(5, 1, 1, 1)`
    with `Descent.defect = -4 < 0`.
  - `bimodal_belowBase_negative_defect` (**D1 separation B**): on below-base
    skip sets `Finset (Fin s_sync)` where 1-clock satisfies `defect = 0`,
    `belowBaseNegSys` (3 vertices, `s_sync = 4`) takes `(6, 3, 2, 8)` with
    `Descent.defect = -9 < 0`.
  - `chain_single_clock_elapsed_six` (**D2 negative control**): a 1-clock
    3-vertex chain (`chainCtrl`, base `stab = 3`) promoted by its own sound
    vertex `x2` (`skipClock {0, 1, 2}`) reaches elapsed `stab = 6 > 3 + 1` with
    one clock, while `activeChanges` remains `3 ≤ 3 + 1`.
  - `grayCode_beats_oneClock_activeChanges` (**D2 separation**): measured in
    schedule-independent `activeChanges`, every 1-clock system on `Fin 2` under
    every clock `W` satisfies `activeChanges ≤ 3`, while the 2-vertex, 4-edge
    bimodal system `grayCodeSys` under `Con(T)` (`M = {0}`) cycles through all
    four Boolean states and achieves `activeChanges = 4`, attaining the
    universal multi-clock ceiling `2 * |V| = 4`.

## Experiments

Run both Python scans with `nu tasks.nu experiments`:

- `experiments/single_clock.py`: checks both single-clock negative controls
  (`singleSkipCtrl`, `chainCtrl`), verifies Time-Warp, Sound Pacman, and all
  single-clock baselines (`stab ≤ |V| + 1`, `activeChanges ≤ |V| + 1`,
  `D_stab ≥ 0` on sound axioms) across 80,000 `(system, axiom-set)` pairs, and
  finds finite-clock hole catalysis and rebound.
- `experiments/two_clock.py`: scans 15,000 3-vertex bimodal systems on
  `M ⊆ {0, 1, 2}`, 5,000 systems on disjoint infinite clocks (`evens` vs.
  `odds`), and verifies all three common-domain / active-change separations
  (`soundVertNegSys`, `belowBaseNegSys`, `grayCodeSys`).

## Usage

```nu
nu tasks.nu build
nu tasks.nu axioms
nu tasks.nu experiments
nu tasks.nu check
nu tasks.nu fmt
```
