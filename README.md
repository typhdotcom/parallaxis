# parallaxis

Multi-clock provability dynamics, arithmetical realization, and `Descent`
defects over theory extensions, in Lean 4 (`v4.34.1`, importing `../descent`
and `../incomplete`).

The library maps three exact regimes of self-referential provability across
clocks (theory extensions):

1. **Phase 1 — Single-Clock Rigidity (`TimeWarp.lean`)**: under one provability
   clock $\\square_A$, every system obeys an exact Mostowski-collapse time-warp
   law. Infinite extensions preserve limits and holes identically (Sound Pacman
   Rigidity), sound base-vertex axioms have non-negative stabilization `Descent`
   defect, below-base skip sets have zero stabilization defect, and intrinsic
   active state-change levels are capped at $|V| + 1$ for *every* clock $W$.
2. **Phase 2 — Multi-Clock Phase Interference, Consensus, and Arithmetical Realization (`Interval.lean`, `Witnesses.lean`, `Separations.lean`, `General.lean`, `Arith.lean`, `ArithWitnesses.lean`)**:
   adding a second, desynchronized clock (even just $\\mathrm{Con}(T)$) breaks
   every single-clock law on the exact same domains and coordinates—igniting
   holes out of a dead vacuum, producing negative stabilization defects on both
   sound base-vertex and below-base skip lattices, and exceeding $|V| + 1$
   active changes—while preserving the per-vertex Interval Law ($\\le 2$ flips
   per vertex, $\\le 2|V|$ active changes globally for conjunctive `MSys`, and
   sharp $\\le 2|V||C|$ for general Boolean `MGSys`) and **disjoint
   infinite-clock consensus**. Via `../incomplete` (de Jongh–Sambin + letterless
   Solovay), every multi-clock `MSys` with letterless clock axioms compiles into
   real arithmetical sentences in any `halts`-sound well-formed extension `env`
   of `natEnv` proving `dneS`, lifting Vacuum Ignition, the 2-Bit Gray Code,
   Hole Catalysis ($+3$), and Hole Rebound ($-4$) directly into arithmetic.
3. **Phase 3 — Infinite-Clock Schism (`Schism.lean`)**: crossing the
   stabilization wall into two-variable quantified provability logic (`QFm` on
   $\\mathbb{N}$, zero ordinals) produces an explicit sentence `parity` holding
   at $0$ and all odd levels while failing at all positive even levels,
   shattering infinite-clock consensus: two disjoint infinite clocks
   (`oddClock` vs. `evenPosClock`) permanently prove vs. refute `parity`.

## Lean (`Parallaxis`)

All nine modules build cleanly with zero `sorry` and zero `native_decide`; all
47 headline theorems audit strictly to `[propext, Classical.choice, Quot.sound]`
via `nu tasks.nu axioms` (`scripts/Axioms.lean`).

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
- `Parallaxis/General.lean`: **General Multi-Clock `MGSys` Sharpness**:
  - `MGSys.card_activeChanges_le`: arbitrary Boolean combinations of boxed
    literals over `|V|` vertices and `|C|` clocks obey the universal ceiling
    `activeChanges ≤ 2 * |V| * |C|`.
  - `mgsys_evenOdd_attains_2kn`: 1-vertex, 2-clock `parityBoxMGSys` on disjoint
    even/odd clocks flips `4 = 2 * 1 * 2` times, attaining the exact ceiling and
    strictly doubling `MSys`'s per-vertex cap `2`.
  - `mgsys_conT_three_flips`: 1-vertex, 2-clock `conTMGSys` flips `3` times
    under `Con(T)` alone (`T` vs. `T + Con(T)`).
- `Parallaxis/Schism.lean`: **Phase 3 Infinite-Clock Schism**:
  - Self-contained two-variable quantified provability language `QFm` / `QTm`
    on `ℕ` (zero ordinals).
  - `Schism.holds_parity_nat`: `Holds n parity ↔ n = 0 ∨ n % 2 = 1`.
  - `Schism.infinite_clock_schism`: two disjoint infinite clocks (`oddClock`
    and `evenPosClock`) permanently prove vs. refute `parity`, shattering
    `MSys.infinite_clock_consensus` across the stabilization wall.
- `Parallaxis/Arith.lean`: **Multi-Clock GL-to-Arithmetic Realization Bridge**:
  - Compiles any `MSys V E C` with letterless clock-axiom formulas
    `ax : C → Modal` via `Incomplete.Modal.solve` (de Jongh–Sambin) and
    `Incomplete.Obj.Letterless` (letterless Solovay).
  - `Arith.lvl_msol` & `Arith.lim_msol`: exact level-by-level and limit
    agreement between `msol S ax` and `S.val (clockOfModal ∘ ax)`.
  - `Arith.arith_satisfies_eqs`: realized arithmetical sentences
    `arithSol S ax T v` provably satisfy the exact multi-clock fixed-point
    equations in `env`.
  - `Arith.arith_tr_iff_limit`, `Arith.arith_provable_base_iff`,
    `Arith.arith_provable_ext_iff`, and `Arith.arith_isHole_ext_iff`: exact
    arithmetical truth, base provability, extended provability (`env + ax c`),
    and extended hole characterization in any `halts`-sound well-formed
    extension `env` of `natEnv` proving `dneS`.
- `Parallaxis/ArithWitnesses.lean`: **Certified Arithmetical Crown Witnesses**:
  - `Arith.con_iff_real_conFormula` & `Arith.provable_con_imp_arithSol_iff`:
    wires `conBimodalAx` directly to `Incomplete.Con T` (`env ⊢ Con T → X v`).
  - `Arith.arith_vacuum_ignition`: three explicit arithmetical sentences that
    are all true and provable in `env` when synchronized on `Pr_T`, yet when
    clock 1 shifts to `Pr_{T + Con(T)}` sentence `0` flips to **false** and
    sentences `1, 2` ignite into **true sentences unprovable even in
    `env + Con(T)`**.
  - `Arith.arith_grayCode_reflection`: two explicit arithmetical sentences over
    `Pr_T` and `Pr_{T + Con(T)}` whose reflection traces visit all four Boolean
    states across levels `0..4`.
  - `Arith.arithHoleField_eq_soundHoleField`, `Arith.arith_sound_hole_catalysis`
    (`Descent.defect = +3`), and `Arith.arith_sound_hole_rebound`
    (`Descent.defect = -4`).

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
