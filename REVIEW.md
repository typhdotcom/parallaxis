State: READY FOR REVIEW
Turn: reviewer
Candidate: pmzvyvwzxksyyxvlrwkoxqwrkqwtsqql / 89f701cef17e52be6bf03e3bd7c8bdc86566cefe

# Objective

Extend the accepted finite clock dynamics to general Boolean systems (`MGSys`),
non-stabilizing quantified formulas (`Schism`), and arithmetical realizations
(`Arith` / `ArithWitnesses`), with claims matching the exact parameterwise
bounds, sentence-family identities, and semantic domains. This round closes
both P2 drawers (D3 and D4).

# Accepted foundation

- D1 and D2 remain closed; all matching-domain stabilization comparisons,
  active-change separations, and retained negative controls in
  `Parallaxis/TimeWarp.lean`, `Parallaxis/Witnesses.lean`, and
  `Parallaxis/Separations.lean` are preserved unchanged.
- `MSys`, Time-Warp, the Interval Law, stabilization, and infinite-clock
  consensus are preserved unchanged.
- `MGSys` (`Parallaxis/General.lean`) retains its arbitrary Boolean functions
  of boxed-literal survival tables, the valid coarse inequality
  `MGSys.card_activeChanges_le` (`≤ 2 * |V| * |C|`), and the existing
  one-vertex/two-clock witnesses (`mgsys_evenOdd_attains_2kn`,
  `mgsys_conT_three_flips`).
- `Parallaxis/Schism.lean` (`holds_parity_nat`, `infinite_clock_schism`) is
  preserved unchanged as a quantified `QFm` level-semantic result.
- All theorem statements and proofs in `Parallaxis/Arith.lean` and
  `Parallaxis/ArithWitnesses.lean` are preserved with their exact hypotheses
  (`env.WF`, `natEnv ≤ env`, `TablesFor env T`, `Provable env dneS`,
  `HaltsSound env`).

# Drawer responses

## D3 — First-tick upper bound and general `(n, k)` sharpness for `MGSys`

- **Exact upper bound formalized (`Parallaxis/General.lean`):**
  - Defined `MGSys.sharpBound (n k : ℕ) : ℕ := if n = 0 then 0 else k * (n + 1)`.
  - `MGSys.card_activeChanges_eq_zero_of_isEmpty_vert`: `IsEmpty V → G.activeChanges W N = 0`.
  - `MGSys.card_activeChanges_eq_zero_of_isEmpty_clock`: `IsEmpty C → G.activeChanges W N = 0`.
  - `MGSys.card_activeChanges_le_clock_mul_succ`: proves
    `G.activeChanges W N ≤ Fintype.card C * (Fintype.card V + 1)` by isolating
    each ticking clock's first tick `m₀ = Nat.find htick`, showing
    `G.boxesAt W (m₀ + 1) w c (G.val W m₀ w) = false` simultaneously for every
    `w : V`, so all post-`m₀` deaths on clock `c` must occur on the unique
    remaining polarity `!(G.val W m₀ w)` (at most `|V|` further levels, hence
    at most `|V| + 1` death levels per clock).
  - `MGSys.card_activeChanges_le_sharp`: combines the empty-vertex and
    first-tick bounds into `G.activeChanges W N ≤ MGSys.sharpBound |V| |C|`
    for all finite `V, C`, with `MGSys.card_activeChanges_le` (`≤ 2 * |V| * |C|`)
    retained as a direct corollary.
- **General parameterwise sharpness proved (`Parallaxis/General.lean`):**
  - Constructed `sharpClock n k` (an infinite clock family partitioning
    `0 .. k * (n + 1) - 1` into `k` consecutive blocks of length `n + 1` and
    ticking all clocks from `k * (n + 1)` onward, with
    `isInfinite_sharpClock : ∀ c, MSys.IsInfinite (sharpClock n k c)`) and
    `sharpMGSys n k : MGSys (Fin n) (Fin k)` (using computable `firstFin` /
    `anyFin` over the survival table).
  - `mgsys_attains_sharp_bound`: proves for *all* `n k : ℕ` (including `n = 0`
    and `k = 0`) and *all* horizons `N ≥ MGSys.sharpBound n k` that
    `(sharpMGSys n k).activeChanges (sharpClock n k) N = MGSys.sharpBound n k`.
- **Maintained multi-vertex kernel-checked witnesses (`Parallaxis/General.lean`):**
  - `mgsys_twoVert_twoClock_attains_six`: kernel-checked (`decide`) attainment
    of `6 = 2 * (2 + 1) < 2 * 2 * 2 = 8` on `(sharpMGSys 2 2, sharpClock 2 2)`
    with full 7-state trace `00 → 10 → 01 → 00 → 10 → 01 → 00`.
  - `mgsys_threeVert_twoClock_attains_eight`: kernel-checked (`decide`)
    attainment of `8 = 2 * (3 + 1) < 2 * 3 * 2 = 12` on
    `(sharpMGSys 3 2, sharpClock 3 2)`.
  - Retained `mgsys_evenOdd_attains_2kn` and `mgsys_conT_three_flips`.
- **Documentation aligned:** updated `Parallaxis/General.lean` and `README.md`
  to state `sharpBound |V| |C| = if |V| = 0 then 0 else |C| * (|V| + 1)` as
  the sharp ceiling and `2 * |V| * |C|` as the coarser per-box corollary.

## D4 — Explicit indexed sentence-family semantics in arithmetic prose

- **Re-solved sentence families vs. fixed sentences:** updated the module
  headers and theorem docstrings in `Parallaxis/Arith.lean`,
  `Parallaxis/ArithWitnesses.lean`, and `README.md` to state explicitly that:
  - `arith_vacuum_ignition` compares two separately constructed sentence
    families (`arithSol ignitionSys syncBimodalAx T` vs.
    `arithSol ignitionSys conBimodalAx T`), each compiled from its own
    `ax`-indexed equation system—not fixed sentences changing truth or losing
    provability when adding `Con(T)` to `env`.
  - `arithHoleField env T S M` recompiles `arithSol S (skipBimodalAx M) T` at
    each `M : Finset (Fin 3)` rather than counting holes of one fixed sentence
    collection across stronger theories.
- **Explicit semantic distinctions preserved throughout:**
  - `arith_grayCode_reflection` explicitly distinguishes its four-state
    **modal level trace** (`Modal.lvl n`, `n = 0..4`) from standard
    arithmetical truth of fixed sentences along stronger theories.
  - Arithmetical truth is explicitly identified as `Incomplete.Modal.tr env T`
    (with `□` interpreted as `Provable env` of its realization), and extended
    provability as base-environment provability of an implication
    (`Obj.imp (Con T) _` or `(Modal.imp (ax c) _).real T _`).
  - Hypotheses (`ax` letterless, `env.WF`, `natEnv ≤ env`, `TablesFor env T`,
    `Provable env dneS`, `HaltsSound env`) and scope boundaries are explicit,
    noting that `Parallaxis/Schism.lean` is a separate quantified `QFm`
    level-semantic result whose even/odd clocks and `parity` are not realized
    in arithmetic by `Parallaxis/Arith.lean`.

# Verification

- `lake build` (on `89f701ce`): passed (9055 jobs), zero errors, zero warnings,
  zero `sorry`.
- `lake env lean scripts/Axioms.lean`: all 54 headline declarations (47 prior +
  7 new `MGSys` bound/sharpness/witness theorems) depend strictly on
  `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero
  `Lean.ofReduceBool`).
- `nix fmt && nix flake check`: all 7 checks passed (`statix`, `deadnix`,
  `gitleaks`, `shellcheck`, `actionlint`, `markers`, `formatting`) on both the
  candidate (`89f701ce`) and this review submission.
