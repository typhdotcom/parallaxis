# parallaxis

Multi-clock provability dynamics and `Descent` defects over theory extensions,
in Lean 4 (`v4.34.1`, importing `../descent`).

A self-referential sentence system (`Holes.Sys`) evaluated under one provability
clock $\\square_A$ obeys an exact Mostowski-collapse time-warp law: sound
extensions never cure or spawn a single hole, only delay stabilization with
non-negative `Descent` defect. Adding a second, desynchronized provability clock
breaks that gauge rigidity completely—even on 100% sound extensions—igniting
holes out of a dead vacuum, unlocking signed `Descent` defects of both signs,
and shattering the single-clock stabilization bound $n + 1$, while preserving
both the per-vertex Interval Law and consensus between disjoint infinite clocks.

## Lean (`Parallaxis`)

All four modules build cleanly with zero `sorry` and zero `native_decide`; every
headline theorem audits to `[propext, Classical.choice, Quot.sound]` via
`nu tasks.nu axioms` (`scripts/Axioms.lean`).

- `Parallaxis/Basic.lean`: `Clock := ℕ → Bool`, multi-clock systems `MSys V E C`
  (generalizing `Holes.Sys` by tagging each edge with a clock `clk : E → C`),
  structurally recursive edge-survival evaluation `boxesAt` / `evalAt` / `val`,
  `lit`, `boxAt`, `boxesAt_eq_true_iff`, and cumulative tick count `ticks`.
- `Parallaxis/Interval.lean`:
  - `MSys.val_eq_interval`: **Multi-Clock Interval Law**—for arbitrary clock
    families `W : C → Clock`, every vertex trace is `ν v ^^ (lo W v ≤ n ∧ n < hi W v)`.
  - `MSys.card_changes_le_two`: every vertex flips at most twice on any horizon.
  - `MSys.card_activeChanges_le_two_mul`: total active state-change levels across
    all `|V|` vertices is at most `2 * |V|`, independent of clock count or stalls.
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
  - `MSys.defect_stabField_eq` and `MSys.defect_stabField_nonneg`: on the
    Boolean lattice `Finset (SoundVert S)` of sound base axioms,
    `Descent.defect S.stabField A B = |M_A ∩ M_B| - |M_{A ∩ B}| ≥ 0`.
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
  - `sound_negative_stab_defect`: 3-vertex **100% Sound Negative Stabilization
    Defect** (`stab = (4, 3, 2, 6)`, `Descent.defect = -5 < 0`, breaking both
    1-clock non-negativity and the single-clock ceiling `3 + 1 = 4`).
  - `finite_clock_catalysis`: 4-vertex **1-Clock Finite-Clock Catalysis**
    (`x0` true-in-limit, `x3` false-in-limit, `{0, 3}` consistent on `{0, 1}`,
    `holes = (1, 1, 1, 0)`, `Descent.defect = 1`).

## Experiments

Run both Python scans with `nu tasks.nu experiments`:

- `experiments/single_clock.py`: checks the Time-Warp and Sound Pacman laws
  across 80,000 `(system, axiom-set)` pairs (zero exceptions) and finds
  finite-clock hole catalysis and rebound.
- `experiments/two_clock.py`: scans 15,000 3-vertex bimodal systems on sound
  skip-sets `M ⊆ {0, 1, 2}` plus 5,000 systems on disjoint infinite clocks
  (`evens` vs. `odds`).

## Usage

```nu
nu tasks.nu build
nu tasks.nu axioms
nu tasks.nu experiments
nu tasks.nu check
nu tasks.nu fmt
```
