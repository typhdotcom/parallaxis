# parallaxis

Multi-clock provability dynamics, arithmetical realization, `Descent` defects
over theory extensions, and quantum-channel clock-skew error correction, in
Lean 4 (`v4.37.0-rc1`, importing `../descent`, `../incomplete`, and `../anamnesis`).

The library maps four exact regimes of self-referential provability across
clocks (theory extensions and intuitionistic vantage points):

1. **Phase 1 — Single-Clock Rigidity (`TimeWarp.lean`)**: under one provability
   clock $\\square_A$, every system obeys an exact Mostowski-collapse time-warp
   law. Infinite extensions preserve limits and holes identically (Sound Pacman
   Rigidity), sound base-vertex axioms have non-negative stabilization `Descent`
   defect, below-base skip sets have zero stabilization defect, and intrinsic
   active state-change levels are capped at $|V| + 1$ for *every* clock $W$.
2. **Phase 2 — Multi-Clock Phase Interference, Consensus, Sharp `MGSys` Optimality, and Arithmetical Realization (`Interval.lean`, `Witnesses.lean`, `Separations.lean`, `General.lean`, `Arith.lean`, `ArithWitnesses.lean`)**:
   adding a second, desynchronized clock (even just $\\mathrm{Con}(T)$) breaks
   every single-clock law on the exact same domains and coordinates—igniting
   holes out of a dead vacuum, producing negative stabilization defects on both
   sound base-vertex and below-base skip lattices, and exceeding $|V| + 1$
   active changes—while preserving the per-vertex Interval Law ($\\le 2$ flips
   per vertex, $\\le 2|V|$ active changes globally for conjunctive `MSys`, and
   the exact parameterwise-sharp ceiling `if |V| = 0 then 0 else |C| * (|V| + 1)`
   for general Boolean `MGSys`) and **disjoint infinite-clock consensus**.
   Via `../incomplete` (de Jongh–Sambin + letterless Solovay), every multi-clock
   `MSys` equipped with **letterless** clock-axiom formulas `ax : C → Modal`
   compiles into an `ax`-indexed family of arithmetical sentences
   `arithSol S ax T` inside any environment `env` satisfying `env.WF`,
   `natEnv ≤ env`, `TablesFor env T`, `Provable env dneS`, and `HaltsSound env`.
   Comparing re-solved sentence families across clock-axiom assignments realizes
   Vacuum Ignition, Hole Catalysis ($+3$), and Hole Rebound ($-4$) under
   `Modal.tr env T` and base-environment implicational provability, and
   certifies the Gray-code reflection trace via `Modal.lvl`.
   With one outgoing edge per vertex, every fair schedule has a two-clock
   realization preserving eventual truth and full-clock provability. On a
   cycle the exact cost of repairing the box-erased equations depends on
   twist parity within each repeated block.
3. **Phase 3 — Infinite-Clock Schism (`Schism.lean`)**: crossing the
   stabilization wall into two-variable quantified provability logic (`QFm` on
   $\\mathbb{N}$, zero ordinals) produces an explicit sentence `parity` holding
   at $0$ and all odd levels while failing at all positive even levels,
   shattering infinite-clock consensus: two disjoint infinite clocks
   (`oddClock` vs. `evenPosClock`) permanently prove vs. refute `parity`. This
   quantified level-semantic result is separate from the letterless
   arithmetical bridge in `Arith.lean`, which does not realize `evenPosClock`,
   `oddClock`, or `parity` in arithmetic.
4. **Phase 4 — 2D Heyting Parallax (`Heyting.lean`)**: lifting from 1D
   timelines $(\\mathbb{N}, \<)$ to 2D Heyting–GL frames $(W, \\le, \\mathrm{acc})$
   with the canonical constructive/classical observer pair $(\\square_i, \\square_c)$
   produces **spatial parallax with zero 1D ruler lag**: $\\square_c^n \\bot \\leftrightarrow \\square_i^n \\bot$
   at every world and every $n$, yet coupling $\\square_i$ and $\\square_c$ still
   creates purely constructive holes and ruler-locked bimodal ignition. Along
   $\\mathrm{acc}$-chains, flatness (`acc`-preservation along $\\le$) guarantees
   the classical 2-flip Interval Law. Allowing nonflat frames permits unbounded
   oscillation (the single-vertex Gödel sentence $x_0 \\leftrightarrow \\neg\\square_i x_0$
   flips $N$ times on the ruler-locked `sawtoothFrame N`). A single countable
   fork frame realizes every Boolean sequence by varying the chain. All countable fork
   masks agree with both bounded theories in Incomplete on uniform checker
   implications, including masks that force every bit after the first.

## Lean (`Parallaxis`)

All 24 modules build without `sorry` or `native_decide`. The 294 declarations
in `scripts/Axioms.lean` use only axioms from `[propext, Classical.choice, Quot.sound]`
as checked by `nu tasks.nu axioms`.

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
- `Parallaxis/General.lean`: **General Multi-Clock `MGSys` Exact Optimality**:
  - `MGSys.sharpBound n k := if n = 0 then 0 else k * (n + 1)`.
  - `MGSys.card_activeChanges_le_clock_mul_succ`,
    `MGSys.card_activeChanges_eq_zero_of_isEmpty_vert`,
    `MGSys.card_activeChanges_eq_zero_of_isEmpty_clock`, and
    `MGSys.card_activeChanges_le_sharp`: each clock's first tick simultaneously
    kills one polarity for every vertex, leaving at most `|V|` remaining boxes
    and thus at most `|V| + 1` death levels per clock, yielding the universal
    ceiling `sharpBound |V| |C|` (with the coarser `2 * |V| * |C|` retained as
    corollary `MGSys.card_activeChanges_le`).
  - `mgsys_attains_sharp_bound`: **parameterwise sharpness for all `(n, k) : ℕ × ℕ`**—
    `(sharpMGSys n k, sharpClock n k)` (with every clock infinite) attains
    `activeChanges = sharpBound n k` for every horizon `N ≥ sharpBound n k`.
  - Maintained concrete kernel-checked witnesses:
    `mgsys_twoVert_twoClock_attains_six` (`6 = 2 * (2 + 1) < 8`),
    `mgsys_threeVert_twoClock_attains_eight` (`8 = 2 * (3 + 1) < 12`),
    `mgsys_evenOdd_attains_2kn` (`4 = 2 * (1 + 1)` on disjoint even/odd clocks),
    and `mgsys_conT_three_flips` (`3` flips on 1 vertex under `Con(T)`).
- `Parallaxis/Schism.lean`: **Phase 3 Infinite-Clock Schism**:
  - Self-contained two-variable quantified provability language `QFm` / `QTm`
    on `ℕ` (zero ordinals).
  - `Schism.holds_parity_nat`: `Holds n parity ↔ n = 0 ∨ n % 2 = 1`.
  - `Schism.infinite_clock_schism`: two disjoint infinite clocks (`oddClock`
    and `evenPosClock`) permanently prove vs. refute `parity`, shattering
    `MSys.infinite_clock_consensus` across the stabilization wall.
- `Parallaxis/Arith.lean`: **Multi-Clock GL-to-Arithmetic Realization Bridge**:
  - Compiles any `MSys V E C` with **letterless** clock-axiom formulas
    `ax : C → Modal` via `Incomplete.Modal.solve` (de Jongh–Sambin) and
    `Incomplete.Obj.Letterless` (letterless Solovay) into an `ax`-indexed
    sentence family `arithSol S ax T`.
  - Requires `env.WF`, `natEnv ≤ env`, finite tables `TablesFor env T`,
    `Provable env dneS`, and (for transfer theorems) `HaltsSound env`. Does not
    realize the quantified `QFm` schism or its even/odd clocks.
  - `Arith.lvl_msol` & `Arith.lim_msol`: exact modal-level (`Modal.lvl`) and
    limit (`Modal.lim`) agreement between `msol S ax` and `S.val (clockOfModal ∘ ax)`.
  - `Arith.arith_satisfies_eqs`: realized arithmetical sentences
    `arithSol S ax T v` provably satisfy the exact `(S, ax)` fixed-point
    equations in `env`.
  - `Arith.arith_tr_iff_limit`, `Arith.arith_provable_base_iff`,
    `Arith.arith_provable_ext_iff`, and `Arith.arith_isHole_ext_iff`:
    arithmetical truth is `Incomplete.Modal.tr env T` (boxes interpreted as
    `Provable env` of their realizations); extended provability relative to
    `ax c` is represented by base-environment provability of the implication
    `(Modal.imp (ax c) (msol S ax (ix v))).real T _`.
- `Parallaxis/ArithWitnesses.lean`: **Certified Arithmetical Witnesses (Re-Solved Families)**:
  - `Arith.con_iff_real_conFormula` & `Arith.provable_con_imp_arithSol_iff`:
    wires `conBimodalAx` directly to `Incomplete.Con T` via base-environment
    implication provability `Provable env (Obj.imp (Con T) (arithSol ...))`.
  - `Arith.arith_vacuum_ignition`: compares two **separately compiled**
    sentence families for `ignitionSys` (not fixed sentences held constant under
    theory extension, since provability of a fixed sentence is preserved when
    adding axioms): the synchronized family `arithSol ignitionSys syncBimodalAx T`
    satisfies its equations and is true (`Modal.tr env T`) and provable in `env`
    at all three vertices, whereas the re-solved family
    `arithSol ignitionSys conBimodalAx T` satisfies its bimodal equations with
    vertex `0` false under `Modal.tr env T` and vertices `1, 2` true under
    `Modal.tr env T` while neither `Con T → X_con(1)` nor `Con T → X_con(2)` is
    provable in `env`.
  - `Arith.arith_grayCode_reflection`: for the re-solved family
    `arithSol grayCodeSys conBimodalAx T`, certifies the bimodal fixed-point
    equations, the four-state **modal level trace** (`Modal.lvl n`, `n = 0..4`;
    not changing standard truth of fixed arithmetic sentences along stronger
    theories), `Modal.tr env T` truth plus non-provability of `Con T → X_0` at
    vertex `0`, and `Modal.tr env T` falsity at vertex `1`.
  - `Arith.arithHoleField_eq_soundHoleField`, `Arith.arith_sound_hole_catalysis`
    (`Descent.defect = +3`), and `Arith.arith_sound_hole_rebound`
    (`Descent.defect = -4`): `arithHoleField env T S M` recompiles the sentence
    family at each `M : Finset (Fin 3)` and matches `soundHoleField S`
    identically.
- `Parallaxis/Repair.lean` classifies schedules on functional graphs. A twist
  is an edge whose literal is false at level zero. A fair clock ticks
  arbitrarily late. The first-tick budget `D` requires at least one tick
  on every edge by level `D`, counting from zero.
  - `Repair.attainable_iff` characterizes which boxes can survive forever.
    Survival agrees across untwisted edges. At a surviving twist the next
    box must die, and another twist must occur within the next `D` edges.
    Every box with no reachable twist survives.
  - `Repair.compress` delays the first tick of each surviving twist until
    `D` and makes all other edges visible from zero. Every changed vertex
    changes as early as possible. Edges may be reassigned independently.
- `Parallaxis/RepairSystem.lean` proves this recurrence for `MSys` with
  one edge per source. The two clock axioms are `⊤` and `¬□^D ⊥`.
  `Graph.arithmetic_compression` re-solves the system under the arithmetic
  hypotheses above. The resulting truth values and base provability agree
  with the original semantic limit and full-clock observations even for
  input clocks outside the letterless language. Intermediate levels and
  observations on other clocks may change.
- `Parallaxis/CycleRepair.lean` counts failed equations after erasing the
  boxes and substituting the limit values. With `W` twists and `S` surviving
  twists, exactly `W − 2S` fail. A shared fair clock leaves all `W` failures.
  `Cycle.budget_frontier` gives the exact feasibility test for any pair of
  bounds on first ticks and failures.
- `Parallaxis/RepairPrice.lean` gives the two perfect survival patterns for
  positive even `W`. Each requires the largest forward gap on its alternating
  set of twists. The word `10100000` has budgets 2 and 6. For odd `W`, a
  single failure forces full joint period. Across all odd words of length
  `N > 0`, the smallest available joint period is the largest power of two
  dividing `N`. A fixed input can use only periods that preserve that word.
- `Parallaxis/RepairRing.lean` transfers the periodic calculation to
  `Fin N`. If the twists and assigned clock streams repeat a block of
  `k` edges with `N = r * k`, the minimum over fair assignments is
  `r * (twists in the block mod 2)`. The period is spatial. In
  `Cycle.arithmetic_optimum` the compiled family provably satisfies its
  boxed equations and its arithmetic truth values attain this minimum
  on the separate box-erased equations.
- `Parallaxis/Heyting.lean`: **2D Heyting–GL Parallax (`□_i` vs `□_c`)**:
  - `HFrame`, `HFm`, and persistence and bimodal `iGL` principles (`holds_mono`,
    `holds_boxI_imp_boxC`, `holds_boxC_dne`, `holds_boxC_lem`, `holds_loebI`,
    `holds_loebC`).
  - `HFrame.hasRulerLock_iff_rankC_eq_rankI` &
    `HFrame.hasRulerLock_of_max_rank_match`: exact characterization of
    zero-lag ruler lock (`∀ w n, □_c^n ⊥ ↔ □_i^n ⊥`) on finite Heyting–GL frames.
  - `parallaxFrame5_rulerLock`, `rulerLocked_constructive_hole`, and
    `rulerLocked_bimodal_ignition`: on the 5-world ruler-locked frame
    `parallaxFrame5` (zero 1D ruler lag), `¬¬□_i ⊥ → □_i ⊥` is `□_c`-provable
    and `□_i`-unprovable at `t`, and our 2-vertex self-referential `HSys`
    (`parallaxIgnitionHSys`) has `x₁` true everywhere when synchronized on `□_c`,
    yet under ruler-locked `(□_i, □_c)` `x₀` becomes a purely constructive hole
    at `t` and `x₁` flips `True → False`.
  - **2D Interval Law Dichotomy**:
    - `flat_heyting_interval_law` & `flat_heyting_card_chainChanges_le_two`: on
      any flat (`acc`-preserving along `≤`) `HFrame`, every conjunctive bimodal
      `MSys` embedded into `HSys` still obeys the exact 2-flip Interval Law
      along every finite `acc`-chain.
    - `sawtoothFrame_rulerLock` & `sawtooth_shatters_interval_law`: allowing
      `acc`-drop along `≤`—even while maintaining Exact Ruler Lock at every
      world and every `n : ℕ`—lets the single-vertex, single-edge **Gödel
      sentence** (`x₀ ↔ ¬□_i x₀`) flip `N` times along a single `acc`-chain in
      `sawtoothFrame N` for every `N : ℕ`.
- `Parallaxis/Fork.lean` identifies the Gödel fixed point with `¬I⊥` on every
  Heyting–GL frame, writing `I` and `C` for the constructive and classical boxes.
  The sawtooth fails `I(IP ∨ ¬IP) → IIP` at height two for `P = ⊥`. Every fork
  satisfies this law, boxed Markov, ruler lock and double transfer. At each
  positive height the two worlds see the same lower worlds. One is maximal,
  and the other refines to a lower maximal world. Exactly when that refinement
  reaches the terminal, both Gödel values are available at this height.
- `Parallaxis/TraceLaw.lean` gives a local test for this freedom. On finite
  ruler-locked frames, validity of `I(I^k⊥ ∨ ¬I⊥) → I^(k+1)⊥` for all positive
  `k` is equivalent to realizing every bit string below every starting world
  down consecutive positive ranks (`HFrame.crossed_iff_allTraces`). For strings
  at prescribed ranks 1 through `n`, `finite_universal` and `HFrame.universal_lower`
  give the exact minimum of `2n + 1` worlds in a nonempty finite frame.
- `Parallaxis/ForkOrder.lean` connects these frames to
  `Incomplete.CheckerStack.fits`. Every countable mask has exactly the uniform
  checker-word implications of both bounded theories. The empty word is isolated.
  Nonempty words compare by length and innermost checker (`I ≤ C`). The probes
  `¬C⊥` and `I⊥ ∨ ¬I⊥` witness every failure already on a fork with `2|v| + 3`
  worlds for target word `v`. In `realize_profile`, the laws at `k ≥ 2` can be
  prescribed independently. A valid law allows either bit at rank `k` and a
  failed law forces true there. This arithmetic comparison covers uniform
  word implications only. The higher laws and traces are frame results.
- `Parallaxis/Completion.lean`: **Capstone Dichotomy, Vacuum Ignition Criterion,
  and Clock-Skew Error Correction**:
  - `MGSys.card_activeChanges_sync_le`, `sync_limit_eq_of_isInfinite`, and
    `sync_isHole_iff_of_isInfinite`: synchronized bimodal collapse baselines.
  - `parallaxis_tfae`: **5-way Synchronization Dichotomy** (`List.TFAE`) for any
    pair of infinite clocks `(W₀, W₁)`: `W₀ ≠ W₁` is equivalent to the existence
    of an `MSys` limit flip, to a `W₀`-hole shift, to a `W₁`-hole shift, and to
    an `MGSys` exceeding the synchronized active-change ceiling `|V| + 1`.
  - `vacuumIgnition_iff_firstTick_ne`: **Exact Vacuum Ignition Criterion**—for
    infinite `(W₀, W₁)`, some synchronized-dead (`stabM = 0`) bimodal `MSys`
    ignites (`stabM > 0`) on `pairClock W₀ W₁` if and only if
    `firstTick W₀ ≠ firstTick W₁`.
  - `majEncode_exact_recovery` & `majEncode_freezes_at_threshold`: **Sharp
    Clock-Skew Error-Correction Threshold**—majority-encoding any single-clock
    `MGSys V Unit` across `2 * t + 1` clocks recovers the exact trace at every
    level and vertex whenever `rogueCount W_ref W ≤ t` (even for arbitrarily
    skewed, paused, or frozen rogue clocks), whereas `frozenCount W ≥ t + 1`
    freezes the encoded system permanently at frame `0`.
- `Parallaxis/Endogenous.lean`: **Endogenous Mutual Clocking, Logical
  Reciprocity, Catalytic Immunity, and Currency Transduction**:
  - `mutual_timeWarp`, `mutual_interval_law`, `mutual_rigidity_dichotomy`, and
    `mutual_starvation_witness`: closing a 1-clock universe by letting `(A, outA)`
    and `(B, outB)` clock each other preserves the 2-flip Interval Law and
    forces an exact dichotomy—if `B`'s mutual limit at `outB` is `true`, `A` is
    100% rigid (identical limit and holes to `fullClock`), whereas if `false`,
    `A` freezes at a finite snapshot. Two solo-`true` Gödel sentences
    (`goedel1Sys`) succeed under one-way clocking (`limit = true` on both sides)
    yet deadlock at frame `0` into permanent `false` with zero ticks under
    mutual clocking (**Mutual Starvation**).
  - `logical_reciprocity`: on the connected 3-vertex bimodal system `recipSys`
    (`out = 0`, its own Gödel sentence), one-way clocking `A → B` preserves
    source `A`'s synchronized baseline (`limit 1 = true`, `¬ IsHole 2`) while
    igniting recipient `B` (`limit 1 = false`, vertex `2` becomes a hole for
    both clocks); mutual clocking produces these changes on **both** subsystems.
    Each output clock equals `skipClock {0}` independently of the partner.
  - `vacuumImmune_tfae` & `immuneVacuumSys_nontrivial_immune`: **Universal-Catalyst
    Theorem for Vacuum Immunity**—4-way `List.TFAE` proving that a bimodal
    `MSys` has `stabM (pairClock W₀ W₁) = 0` for *every* clock pair `(W₀, W₁)`
    (infinite or finite) iff it survives all infinite pairs iff it survives the
    three minimal `Con(T)` probes `(fullClock, fullClock)`,
    `(fullClock, skipClock {0})`, and `(skipClock {0}, fullClock)` iff its
    frame-0 failing-edge survival tables preserve `evalAt (fun _ => true)`.
    `immuneVacuumSys` exhibits a nontrivial two-clock immune vacuum with
    genuinely dying edges on both clocks.
  - `Heyting.seed_bit_conservation`, `Heyting.flat_goedel_bias_dominates`, and
    `Heyting.sawtooth_currency_transduction`: establishes the 1-bit Seed ledger
    `seedBias p + binEntropy p ≥ Real.log 2` for `p ∈ [0, 1]`, proves that on
    every flat Heyting–GL frame and every `acc`-chain of length `N + 1` the
    Gödel sentence `goedelMSys` recovers classical negation (`g ↔ ¬□_i g`), is
    `False` at most once, and satisfies `seedBias ≥ ((N - 1) / (N + 1)) * log 2`,
    while on the ruler-locked `sawtoothFrame (2 * m + 1)` it hits `freq = 1 / 2`,
    `seedBias = 0`, and `binEntropy = Real.log 2` identically. This entropy is
    binary marginal entropy at a uniformly sampled chain position; the ledger
    depends only on frequency and is unchanged by temporal reordering.
- `Parallaxis/QuantumGap.lean`: **Distance-Halving, Quantum Singleton Gap, and
  Radial Stratification**:
  - `unknownGapWidth_eq`, `erasureGapWidth_eq`, and
    `unknownSkew_three_phase_hamming`: exact Hamming-ball three-phase
    classification (`exactEvolution`, `ambiguityGap`, `exactFreeze`) for
    transversal ticks on length-`n`, distance-`d` block codes with ambiguity
    gap width `n - 2 * ⌊(d - 1) / 2⌋ - 1`.
  - `unknownGapWidth_eq_zero_iff` & `classical_majority_two_phase`: for
    `1 ≤ d ≤ n`, the unknown-skew gap vanishes iff `d = n ∧ Odd n` (uniquely
    recovering `Completion.lean`'s `2 * t + 1` majority cliff).
  - `erasureGapWidth_eq_zero_iff_mds`, `quantum_singleton_forces_gap`,
    `quantum_singleton_odd_saturation`, and `quantum_singleton_forbids_zero_gap`:
    under the Quantum Singleton bound (`2 * d - 1 ≤ n`), known-erasure recovery
    has zero gap iff `n = 2 * d - 1` (Quantum MDS), while unknown-skew recovery
    is forced into an ambiguity gap of width `≥ d - 1 ≥ 2 * t` (strictly
    positive for `d ≥ 2`, saturated at `n = 4 * t + 1` for odd `d = 2 * t + 1`).
  - `adh_312_gap_profile`, `happy_513_gap_profile`, and
    `qudit_mds_915_gap_profile`: exact parameter specializations matching
    `[[3,1,2]]_3`, `[[5,1,3]]_2`, and `[[9,1,5]]_q`.
  - `concatLayer_strictly_subMDS` & `radial_three_zone_coexistence`:
    concatenation preserves the Singleton bound, is strictly sub-MDS for
    `d₁, d₂ ≥ 2`, and 3-layer radial Singleton codes with `t_mid ≥ 1` admit
    simultaneous coexistence of frozen outer rind, stretched-horizon gap shell,
    and active deep core.
- `Parallaxis/QuantumChannel.lean`: **Anamnesis-Backed Quantum Channels, Choi
  Certificates, Exact 3-Qutrit ADH Decoupling, and Three-Zone Channel
  Separation**:
  - `bellState`, `bellState_isPure`, `traceRight_bellState`, `choiState`,
    `choiState_eq_iff`, `choiState_conjMap_isPure`, and
    `vonNeumannEntropy_choiState_isometry`: constructs normalized Choi density
    operators on `Anamnesis.Density` for any `Anamnesis.IsChannel`, proves
    Choi–Jamiołkowski faithfulness (`choiState Φ = choiState Ψ ↔ Φ = Ψ`), and
    proves every isometric channel `conjMap V` has a pure Choi state with zero
    `Anamnesis.vonNeumannEntropy`.
  - `depolChannel_preserves_uniform`, `choiState_depolChannel`, and
    `depolChannel_choiState_ne_isometry`: universal discriminating separation
    for every dimension `|ι| ≥ 2`—the completely depolarizing channel preserves
    `Density.uniform ι` identically yet has Choi state `Density.uniform (ι × ι)`,
    which is never pure and therefore differs from `conjMap U` for every
    isometry/unitary `U`.
  - `adhV_isometry`, `adhV_logicalX`, `adh_refDecoupled_all_sites`,
    `adh_site2_marginal_uniform`, `unrecV_isometry`, `unrecV_refSite2_eq_bell`,
    `unrecV_not_refDecoupled_site2`, `unrecV_active_pair_blind`,
    `d10Transport_conj_adhFullTick`, `d10ControlV_isometry`,
    `d10ControlV_logicalX`, `d10ControlV_active_pair_blind`,
    `d10ControlV_partial_tick_active_pair_eq`,
    `d10ControlV_refSite2_eq_transported_bell`, and
    `d10ControlV_not_refDecoupled_site2`: formalizes the exact 3-qutrit
    Almheiri–Dong–Harlow encoder `adhV` together with the production physical
    tick `adhFullTick = Z3 ⊗ (X3 Z3) ⊗ (X3² Z3)`, proves `adhVᴴ * adhV = 1`,
    proves `adhFullTick * adhV = adhV * qutritX`, proves exact ADH eq. 19
    reference decoupling `ρ_RE = (I/3) ⊗ (I/3)` on all three erased sites
    `E ∈ {0, 1, 2}`, and proves the site-2 marginal is `I/3` for every logical
    `Density (Fin 3)`. Transports the canonical site-2 building block `unrecV`
    by the local unitary `d10Transport = I ⊗ d10W1 ⊗ d10W2` (mapping
    `(adhU0, adhU1, adhU2)` to `(Z3, Z3, X3)`) to construct the fixed-tick
    formal D10 negative control `d10ControlV`, proving isometry, full-product
    logical-`X` intertwining with the exact production ADH factors, all-input
    active-pair blindness, all-input active-pair agreement with the logical-`X`
    target after the partial tick `adhPartialTick = adhU0 ⊗ adhU1 ⊗ I`, and
    site-2 reference-decoupling failure (transported pure Bell state).
  - `isChannel_inducedLogicalChannel`,
    `inducedLogicalChannel_eq_conjMap_of_recovery`, and
    `three_zone_channel_separation`: proves CPTP closure of hierarchical
    logical-channel contraction `conjMap Vᴴ ∘ₗ R ∘ₗ Φ_phys ∘ₗ conjMap V`, exact
    unitary collapse under recovery, and pairwise channel + Choi separation of
    exact freeze, non-unitary stretched-horizon gap channels, and coherent ticks.
- `Parallaxis/QuantumNoCloning.lean`: **Operational No-Cloning Derivation of the
  Quantum Singleton Bound, Bit-Flip Sharp-Cliff Separation, and Exact `[[5,1,3]]`
  HaPPY Channels**:
  - `purity_traceRight_eq_traceLeft`, `no_complementary_decoupling`,
    `quantum_singleton_from_no_cloning`, and
    `operational_quantum_singleton_forces_gap`: proves bipartite purity symmetry
    `Tr(ρ_A²) = Tr(ρ_B²)` for pure states in `Anamnesis`, derives complementary
    no-cloning (`¬(ρ_RA = ρ_R ⊗ ρ_A ∧ ρ_RB = ρ_R ⊗ ρ_B)` for `2 ≤ |ι_R|`), and
    proves the Quantum Singleton bound `2 * d - 1 ≤ n` directly from
    `(d - 1)`-site reference decoupling (`DecoupledOnSites`), discharging the
    Singleton assumption of `QuantumGap.quantum_singleton_forces_gap`.
  - `rep3V_isometry`, `isChannel_rep3Recovery`,
    `rep3_sharp_cliff_all_quantum_states`, and `rep3_not_decoupled_site0`:
    formalizes the 3-qubit bit-flip code `rep3V` and its 4-Kraus recovery
    `rep3Recovery`, proving a zero-gap sharp cliff across all 8 freeze patterns
    under `X ⊗ X ⊗ X` for *every* quantum density matrix (`k ≤ 1` gives exact
    `conjMap pauliX`, `2 ≤ k` gives exact `conjMap 1`), while proving why it
    evades no-cloning (`¬ DecoupledOnSites rep3V {0}` because single-site `Z₀`
    already leaks logical `Z`).
  - `happyV_isometry`, `happy_knill_laflamme`, `isChannel_happyRecovery`,
    `happyV_transversal_K`, `isChannel_happyChannel`,
    `depolChannel_eq_pauli_avg`, `happy513_three_phase_channels`, and
    `happy513_unconditional_three_zone_separation`: formalizes the exact 5-qubit
    `[[5,1,3]]` HaPPY encoder `happyV`, 16-syndrome Knill–Laflamme conditions,
    CPTP recovery `happyRecovery`, transversal Clifford tick `cliffordK = S * H`,
    and exact induced bulk channel for all 32 boundary freeze subsets
    (`k ≤ 1 ↦ conjMap cliffordK`, `k = 2 ↦ (1/4) • conjMap cliffordK + (3/4) • depolChannel Bool`,
    `k = 3 ↦ (1/4) • conjMap 1 + (3/4) • depolChannel Bool`, `k ≥ 4 ↦ conjMap 1`),
    unconditionally discharging every assumption of
    `QuantumChannel.three_zone_channel_separation` without assuming a mixed
    horizon channel.
- `Parallaxis/QuantumRadial.lean`: **Exact Multi-Layer Radial HaPPY Tree,
  3-Channel Cone Closure, 125-Clock Simultaneous Stratification, and
  Infinite-Depth RG Phase Diagram**:
  - `tensorChannel5_conjMap`, `tensorChannel5_comp`, `happyBulkStep_comp_K`,
    `happyBulkStep_rot5`, `happy_threeSite_logicals`,
    `happyRecovery_comm_logical`, `happyBulkStep_baseChan_depol`,
    `happyBulkStep_baseChan`, and `happyBulkStep_cone_closed`: constructs the
    exact 5-qubit tensor product `tensorChannel5` of arbitrary single-qubit
    linear maps and proves exact 243-pattern closure of the 3-channel simplex
    `simplexChan a b := a • conjMap K + b • conjMap 1 + (1 - a - b) • D`
    under `happyBulkStep` with universal 5-linear RG polynomial
    `happyPoly a = ∑_{|S| ≥ 4} ∏_{i ∈ S} a_i ∏_{j ∉ S} (1 - a_j) + (1/4) ∑_{|S| = 3} ...`.
    All 141 patterns with `n_K ≤ 2 ∧ n_I ≤ 2` collapse to `depolChannel Bool`
    via 3-site logical Pauli cleaning and Clifford–Pauli intertwining. The
    remaining 70 patterns containing depolarizing sites split into 10
    single-site-correctable patterns and 60 two-site syndrome-decoupling cases.
  - `happyTreeChannel_exact`, `isChannel_happyTreeChannel`,
    `happyV_site_marginal_uniform`, `radial125_simultaneous_three_zones`, and
    `radial125_horizon_migration`: lifts single-block contraction to arbitrary
    depth `L : ℕ` (`5^L` boundary clocks), proves every single-site reduced
    wire marginal of `happyV * ρ * happyVᴴ` is identically `I / 2` for every
    logical `ρ : Density Bool` and every site `j : Fin 5`, and certifies on a
    single common 125-clock depth-3 boundary tree (`pat3Zone`) the simultaneous
    coexistence of exact freeze at the outer rind (`r = 2`), strictly mixed
    non-pure stretched horizon `(1/4) • conjMap K + (3/4) • D` at `r = 1`, and
    exact coherent tick `conjMap K` at the deep core (`r = 0`), plus inward
    horizon migration to `(37/64) • conjMap K + (27/64) • D` at `r = 0` on
    `patMigrated`.
  - `happyPoly_const`, `happyBulkStep_homogeneous`, `maj5RG_sharp_cliff`,
    `happyRG_critical_point`, and `happyRG_three_thermodynamic_phases`: proves
    homogeneous simplex closure and convergence of the scalar iterates
    `a_L = happyRG^[L] (1 - p)` and `b_L = happyRG^[L] p`, for `p ∈ [0, 1]`,
    with `happyRG x = (5/2) x³ - (3/2) x⁵`
    and unstable critical point `x_* = √(2/3)`, separating quantum holographic
    clocks from 5-clock classical majority (`maj5RG x = x³(10 - 15x + 6x²)`,
    zero-width sharp cliff at `p_c = 1/2` with `maj5RG (1 - p) + maj5RG p = 1`)
    by an exact scalar-flow **depolarizing stretched-horizon phase** on
    `p ∈ (1 - √(2/3), √(2/3))` of width `2√(2/3) - 1 > 3/5`.
  - `bernoulliTreeWeight_nonneg`, `bernoulliTreeWeight_sum_one`,
    `bernoulliTreeWeight_leaf_marginal`, `iidHappyTreeChannel_succ`,
    `iidHappyTreeChannel_eq_simplexChan`, `isChannel_iidHappyTreeChannel`,
    `iidHappyTreeChannel_three_thermodynamic_phases`,
    `iidHappyTreeChannel_depth1_half`, `iidHappyTreeChannel_endpoints`, and
    `correlatedTree_negative_control`: defines the finite independent
    Bernoulli(`p`) product law on `BoundaryTree L`, defines the ensemble-averaged
    tree channel `iidHappyTreeChannel p L` directly as the finite weighted sum
    of `happyTreeChannel L T`, derives `iidHappyTreeChannel p (L + 1) = happyBulkStep (fun _ => iidHappyTreeChannel p L)` from product independence
    and channel multilinearity (`happyBulkStep_sum_smul`), identifies
    `iidHappyTreeChannel p L = simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)`
    at every depth `L`, and proves **ensemble-average** channel-application and
    normalized Choi-matrix convergence in the canonical finite-dimensional
    product (entrywise) topology across all three open phases and the stationary
    critical boundary `p = 1 - √(2/3)` (establishing ensemble-average
    convergence only; no samplewise or almost-sure convergence for individual
    trees is claimed). Certifies the depth-1 `p = 1/2` ensemble mean
    `(17/64, 17/64, 30/64)` contrasted against individual depth-1 realizations
    (`treeTickCoeff 1 T ∈ {0, 1/4, 1}`), the exact endpoints `p = 0, 1`, and a
    globally correlated negative control (`corrHappyTreeChannel`) sharing the
    exact same one-leaf freeze marginals `p` at every leaf while remaining stuck
    at `simplexChan (1 - p) p` at every depth `L`.

## Experiments

Run the five clock and frame scans with `nu tasks.nu experiments`.

- `experiments/single_clock.py`: checks both single-clock negative controls
  (`singleSkipCtrl`, `chainCtrl`), verifies Time-Warp, Sound Pacman, and all
  single-clock baselines (`stab ≤ |V| + 1`, `activeChanges ≤ |V| + 1`,
  `D_stab ≥ 0` on sound axioms) across 80,000 `(system, axiom-set)` pairs, and
  finds finite-clock hole catalysis and rebound.
- `experiments/two_clock.py`: scans 15,000 3-vertex bimodal systems on
  `M ⊆ {0, 1, 2}`, 5,000 systems on disjoint infinite clocks (`evens` vs.
  `odds`), and verifies all three common-domain / active-change separations
  (`soundVertNegSys`, `belowBaseNegSys`, `grayCodeSys`).
- `experiments/heyting_parallax.py`: verifies `parallaxFrame5` ruler lock,
  purely constructive hole, ruler-locked bimodal `HSys` ignition, and
  `sawtoothFrame N` Gödel-sentence oscillation.
- `experiments/fork_scan.py` enumerates all 32 fork masks through height five,
  all predicates on each frame, all word pairs shorter than its height, the
  crossed laws with a world above the tested rank, and all Gödel traces.
- `experiments/cycles.py` checks every twist word through length ten against
  the bimodal evaluator, every suffix assignment with delays from zero
  through the cycle length up to length five, and seeded irregular fair
  schedules. It checks delay thresholds, failures, truth traces and periods.
- `experiments/quantum_testbed.py`: verified quantum-physics falsification suite
  (`nu tasks.nu quantum`, via `uv` + `numpy`) enforcing density-matrix validity,
  explicit outcome tolerances, and maintained fault-detection tests across four
  finite-dimensional models:
  - 3-qutrit ADH reference-decoupling erasure certificates (`rho_RE = rho_R ⊗ rho_E`
    on all three sites, rejecting an unrecoverable negative-control encoder)
    separated from unknown-location Knill–Laflamme checks, plus `[[5,1,3]]` HaPPY
    syndrome recovery, frame-0 freeze, intermediate decoherence gap, Haar-random
    rogue clock, staggered skew, and 3-qubit continuous-angle sweep;
  - mutually-gated Page–Wootters / Wheeler–DeWitt deadlock, live-seed
    superpositions, tunneling escape, explicit Feynman–Kitaev constraint
    matrix checks (`||H_FK |Psi>|| ≤ 1e-10` with non-history negative control),
    and history-state entropy;
  - unitary 4-qubit Ising vs. 3-level causal-record CPTP two-clock vacuum ignition;
  - binary-chain flip-density / Markov-1 conditional entropy, and a 4-qubit cut
    reporting bipartite entanglement `S(rho_A)`, single-qubit marginal deviation
    `max_i ||rho_i - I/2||` (1-body invariance only), and the named two-body
    interaction energy `⟨H_int⟩` for `H_int = -Z_0 Z_1 - Z_2 Z_3` (which shifts
    from `-2` to `0` on the first step, rejecting blanket local-energy invariance).
- `experiments/radial_happy.py`: exact multi-layer radial `[[5,1,3]]` HaPPY tree
  simulation (`nu tasks.nu radial`, via `uv` + `numpy`) using qubit Choi-matrix
  contraction cross-checked against brute-force `512 × 512` dense evolution on a
  2-layer 9-qubit tree (`||rho_hier - rho_dense||_F = 4.92e-16`), verifying:
  - 2-layer (25-clock) radial healing, stretched-horizon gap, and freeze
    transitions certified via full-channel Choi residuals;
  - 3-layer (125-clock) simultaneous three-zone radial channel stratification
    composed in one boundary pattern (exact identity freeze at `r = 2`,
    non-unitary stretched-horizon channel with normalized Choi spectrum
    `[3/16, 3/16, 3/16, 7/16]` at `r = 1`, exact coherent tick at `r = 0`),
    plus inward horizon migration into the core;
  - explicit separation of full-channel certificates, actual encoded-tree wire
    marginals at named decoding cuts (where both internal shells carry `I/2`
    with output entropy `ln 2` and overlap `0.5` despite distinct channel
    phases), and standalone pure-input channel probes;
  - maintained fault-detection and discriminating controls (including rejection
    of an `I/2`-preserving depolarizing channel by coherent freeze and tick Choi
    certificates).

## Usage

```nu
nu tasks.nu build
nu tasks.nu axioms
nu tasks.nu experiments
nu tasks.nu quantum
nu tasks.nu radial
nu tasks.nu check
nu tasks.nu fmt
```
