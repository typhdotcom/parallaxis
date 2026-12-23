# Parallaxis

Multi-clock provability dynamics, arithmetical realization, [`Descent`](https://github.com/typhdotcom/descent) defects over theory extensions, 2D Heyting–GL parallax, and quantum-channel clock-skew error correction in Lean 4 (importing [`Descent`](https://github.com/typhdotcom/descent), [`Incomplete`](https://github.com/typhdotcom/incomplete), and [`Anamnesis`](https://github.com/typhdotcom/anamnesis)).

Parallaxis maps four regimes of self-referential provability across clocks (theory extensions, intuitionistic vantages, and quantum error-correcting encoders): single-clock Mostowski-collapse rigidity vs. multi-clock phase interference and exact `MGSys` transition ceilings; letterless arithmetical realization, cycle schedule repair, and endogenous mutual clocking; quantified infinite-clock schism and ruler-locked 2D Heyting–GL oscillation; and an operational no-cloning derivation of the Quantum Singleton bound forcing a macroscopic stretched-horizon RG phase on radial `[[5,1,3]]` HaPPY trees.

## Headline Results

Seven headline theorems are exported for independent verification in [`comparator/Challenge.lean`](comparator/Challenge.lean) and proved in [`comparator/Solution.lean`](comparator/Solution.lean) (with every proof living strictly outside `Challenge.lean`'s imports):

| Result | Statement | Challenge / Proof |
| --- | --- | --- |
| Time-Warp, Interval Law, & consensus | Single-clock `MSys` obeys `val1 W n = valBase (ticks W n)`; every multi-clock `MSys` vertex flips `≤ 2` times (`≤ 2 · card V` active changes globally) and no two infinite clocks render opposite provability verdicts | [statement](comparator/Challenge.lean#L21-L33 "lean:Headline.interval_law_timewarp_and_consensus") / [proof](comparator/Solution.lean#L31-L43 "lean:Headline.interval_law_timewarp_and_consensus") |
| Sharp `MGSys` ceiling & sync dichotomy | General Boolean `MGSys` has sharp active-change ceiling `if n = 0 then 0 else k * (n + 1)` attained for every `(n, k)` on infinite clocks; two infinite clocks satisfy `W₀ ≠ W₁` iff some bimodal `MSys` flips its limit relative to synchronized `W₀` | [statement](comparator/Challenge.lean#L47-L64 "lean:Headline.mgsys_sharp_ceiling_and_sync_dichotomy") / [proof](comparator/Solution.lean#L59-L76 "lean:Headline.mgsys_sharp_ceiling_and_sync_dichotomy") |
| Periodic cycle repair & period floor | On periodic ring `MSys` (`N = r * k`), every `k`-periodic fair schedule suffers at least `r * (twists mod 2)` failed unboxed equations, attained by a 2-clock periodic fair schedule; the least period admitting an odd-twist `n`-block is `2 ^ n.factorization 2` | [statement](comparator/Challenge.lean#L101-L120 "lean:Headline.cycle_repair_optimum_and_period_floor") / [proof](comparator/Solution.lean#L147-L166 "lean:Headline.cycle_repair_optimum_and_period_floor") |
| Endogenous clocking & vacuum immunity | Mutually clocked single-clock systems stay rigid if the partner limits to `true` and otherwise freeze (mutual starvation for two Gödel sentences); universal bimodal vacuum immunity reduces to three minimal `Con(T)` probes | [statement](comparator/Challenge.lean#L153-L177 "lean:Headline.endogenous_mutual_clocking_and_vacuum_immunity") / [proof](comparator/Solution.lean#L225-L249 "lean:Headline.endogenous_mutual_clocking_and_vacuum_immunity") |
| Quantified schism & 2D Heyting dichotomy | Two-variable `QFm` shatters infinite-clock consensus via disjoint infinite clocks; on 2D Heyting–GL frames, flatness enforces `≤ 2` flips along every `acc`-chain while ruler-locked nonflat frames let the Gödel sentence flip `N` times | [statement](comparator/Challenge.lean#L183-L197 "lean:Headline.quantified_schism_and_heyting_interval_dichotomy") / [proof](comparator/Solution.lean#L348-L362 "lean:Headline.quantified_schism_and_heyting_interval_dichotomy") |
| Operational Quantum Singleton & gap | Bipartite purity symmetry and no-cloning derive `2 * d - 1 ≤ n` directly from `(d - 1)`-site reference decoupling; unknown-skew gap vanishes iff `d = n ∧ Odd n` (classical majority), while Singleton forces gap `≥ d - 1` for `d ≥ 2` | [statement](comparator/Challenge.lean#L212-L233 "lean:Headline.operational_quantum_singleton_and_gap") / [proof](comparator/Solution.lean#L391-L412 "lean:Headline.operational_quantum_singleton_and_gap") |
| `[[5,1,3]]` HaPPY channels & 3-phase RG | Exact bulk channels for all 32 single-block freeze patterns and depth-`L` i.i.d. Bernoulli(`p`) tree channel `simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)` with critical point `√(2/3)` and a depolarizing phase of width `> 3/5`, contrasting with 5-clock classical majority | [statement](comparator/Challenge.lean#L241-L264 "lean:Headline.happy513_rg_three_phases") / [proof](comparator/Solution.lean#L433-L456 "lean:Headline.happy513_rg_three_phases") |

Additional results proved across the library:

- **Arithmetical realization & schedule compression**: compiles letterless-clock `MSys` into arithmetical fixed-point sentence families via `Incomplete` (realizing Vacuum Ignition, Hole Catalysis `+3`, and Hole Rebound `-4`), compresses arbitrary fair functional-graph schedules to two letterless clocks, and transfers cycle repair optima into arithmetic ([`Parallaxis/Arith.lean`](Parallaxis/Arith.lean), [`Parallaxis/RepairSystem.lean`](Parallaxis/RepairSystem.lean), [`Parallaxis/RepairRing.lean`](Parallaxis/RepairRing.lean)).
- **Logical reciprocity & currency transduction**: on a 3-vertex bimodal system, one-way clocking ignites only the recipient while mutual clocking ignites both sides; marginal frequency ledgers separate flat Heyting frames from ruler-locked sawtooth chains ([`Parallaxis/Endogenous.lean`](Parallaxis/Endogenous.lean)).
- **Fork frames & checker-stack order**: fork frames characterize full Gödel trace freedom via crossed laws, and countable fork masks agree with `Incomplete.CheckerStack.fits` on uniform checker-word implications ([`Parallaxis/Fork.lean`](Parallaxis/Fork.lean), [`Parallaxis/TraceLaw.lean`](Parallaxis/TraceLaw.lean), [`Parallaxis/ForkOrder.lean`](Parallaxis/ForkOrder.lean)).
- **ADH decoupling, 125-clock stratification, & correlated control**: exact 3-qutrit ADH reference decoupling vs. a fixed-tick unrecoverable control, 243-pattern 3-channel simplex closure, 125-clock simultaneous three-zone stratification with uniform internal wire marginals, and a globally correlated tree negative control ([`Parallaxis/QuantumChannel.lean`](Parallaxis/QuantumChannel.lean), [`Parallaxis/QuantumRadial.lean`](Parallaxis/QuantumRadial.lean)).

## Scope Notes

- Arithmetical realization ([`Parallaxis/Arith.lean`](Parallaxis/Arith.lean)) applies to **letterless** clock-axiom formulas and compares separately compiled sentence families across clock assignments; the quantified `QFm` schism ([`Parallaxis/Schism.lean`](Parallaxis/Schism.lean)) is a separate level-semantic result on `ℕ`.
- Infinite-depth HaPPY tree limits ([`Parallaxis/QuantumRadial.lean`](Parallaxis/QuantumRadial.lean)) establish **ensemble-average** channel and normalized Choi convergence under independent Bernoulli(`p`) boundary freezes; no samplewise or almost-sure convergence is claimed.

## Documentation

- [Multi-Clock Dynamics, Rigidity, and Synchronization](docs/clocks-and-rigidity.md) — Time-Warp, infinite-clock rigidity, `Descent` defects, multi-clock Interval Law, consensus, sharp `MGSys` optimality, `parallaxis_tfae`, and `2t + 1` majority clock-skew recovery.
- [Arithmetical Realization, Schedule Repair, and Endogenous Clocks](docs/arithmetic-and-repair.md) — GL-to-arithmetic compilation via `Incomplete`, functional-graph compression, cycle twist-parity optima, mutual clocking, and catalytic vacuum immunity.
- [Quantified Schism and 2D Heyting Parallax](docs/schism-and-heyting.md) — `QFm` `parity` schism, Heyting–GL `(□_i, □_c)` ruler lock, flat vs. sawtooth Interval Law dichotomy, fork frames, crossed trace laws, and `CheckerStack` order.
- [Quantum Clock Error Correction and Radial HaPPY RG Flow](docs/quantum-clock-correction.md) — Hamming-ball gap dichotomy, Choi certificates, ADH decoupling, operational no-cloning Quantum Singleton bound, 3-qubit bit-flip vs. `[[5,1,3]]` HaPPY channels, 125-clock stratification, and i.i.d. Bernoulli RG limits.
- [Empirical Scans and Quantum Testbeds](docs/experiments.md) — standalone Python/NumPy scan and falsification suites under `experiments/`.
- Structured findings live in [`docs/Blueprint.lean`](docs/Blueprint.lean) and export to [`docs/findings.json`](docs/findings.json).

## Layout

| Path | Contents |
| --- | --- |
| [`Parallaxis/Basic.lean`](Parallaxis/Basic.lean), [`Interval.lean`](Parallaxis/Interval.lean), [`TimeWarp.lean`](Parallaxis/TimeWarp.lean), [`General.lean`](Parallaxis/General.lean), [`Completion.lean`](Parallaxis/Completion.lean) | `MSys`, Interval Law, consensus, Time-Warp, `MGSys` sharp ceiling, `parallaxis_tfae`, majority recovery |
| [`Parallaxis/Witnesses.lean`](Parallaxis/Witnesses.lean), [`Separations.lean`](Parallaxis/Separations.lean), [`Endogenous.lean`](Parallaxis/Endogenous.lean) | Certified two-clock witnesses, negative controls, mutual clocking, vacuum immunity |
| [`Parallaxis/Arith.lean`](Parallaxis/Arith.lean), [`ArithWitnesses.lean`](Parallaxis/ArithWitnesses.lean), [`Repair.lean`](Parallaxis/Repair.lean), [`CycleRepair.lean`](Parallaxis/CycleRepair.lean), [`RepairPrice.lean`](Parallaxis/RepairPrice.lean), [`RepairSystem.lean`](Parallaxis/RepairSystem.lean), [`RepairRing.lean`](Parallaxis/RepairRing.lean) | `Incomplete` arithmetical realization bridge, schedule compression, cycle repair optima |
| [`Parallaxis/SchismDefs.lean`](Parallaxis/SchismDefs.lean), [`Schism.lean`](Parallaxis/Schism.lean), [`HeytingDefs.lean`](Parallaxis/HeytingDefs.lean), [`Heyting.lean`](Parallaxis/Heyting.lean), [`Fork.lean`](Parallaxis/Fork.lean), [`TraceLaw.lean`](Parallaxis/TraceLaw.lean), [`ForkOrder.lean`](Parallaxis/ForkOrder.lean) | `QFm` infinite-clock schism, 2D Heyting–GL frames, sawtooth oscillation, fork trace laws & `CheckerStack` order |
| [`Parallaxis/QuantumGap.lean`](Parallaxis/QuantumGap.lean), [`QuantumDefs.lean`](Parallaxis/QuantumDefs.lean), [`QuantumChannel.lean`](Parallaxis/QuantumChannel.lean), [`QuantumNoCloning.lean`](Parallaxis/QuantumNoCloning.lean), [`QuantumRadial.lean`](Parallaxis/QuantumRadial.lean) | Singleton gap, Choi certificates, ADH decoupling, operational no-cloning Singleton bound, `[[5,1,3]]` HaPPY channels & radial RG flow |
| [`comparator/`](comparator/Challenge.lean) | Independent Comparator challenge and solution modules |
| [`experiments/`](experiments/single_clock.py) | Standalone Python/NumPy scan and quantum falsification testbeds |

## Building and Verification

Requires a Nix development shell (or Lean matching [`lean-toolchain`](lean-toolchain)):

```nu
nix develop -c lake exe cache get
nix develop -c lake build Parallaxis comparator.Solution --wfail
nix develop -c lake build comparator.Challenge
nix develop -c lake env lean --trust=0 comparator/axiom-audit.lean
nix develop -c math-docs check --built
nix develop -c math-verify
nix flake check
```

To run the standalone numerical scans and quantum testbeds:

```nu
nix develop -c nu tasks.nu experiments
nix develop -c nu tasks.nu quantum
nix develop -c nu tasks.nu radial
```

Licensed under the [Apache License 2.0](LICENSE). [Formalization metadata](comparator/formalization.yaml).
