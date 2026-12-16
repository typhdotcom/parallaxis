# Parallaxis

Multi-clock provability dynamics, arithmetical realization, `Descent` defects over theory extensions, 2D Heyting–GL parallax, and quantum-channel clock-skew error correction in Lean 4 (importing `Descent`, `Incomplete`, and `Anamnesis`).

Parallaxis maps four regimes of self-referential provability across clocks (theory extensions, intuitionistic vantages, and quantum error-correcting encoders): single-clock Mostowski-collapse rigidity vs. multi-clock phase interference and exact `MGSys` transition ceilings; letterless arithmetical realization, cycle schedule repair, and endogenous mutual clocking; quantified infinite-clock schism and ruler-locked 2D Heyting–GL oscillation; and an operational no-cloning derivation of the Quantum Singleton bound forcing a macroscopic stretched-horizon RG phase on radial `[[5,1,3]]` HaPPY trees.

## Headline Results

Four flagship theorems are exported for independent verification in [`comparator/Challenge.lean`](comparator/Challenge.lean) and proved in [`comparator/Solution.lean`](comparator/Solution.lean) (with every proof living strictly outside `Challenge.lean`'s imports):

| Result | Statement | Challenge / Proof |
| --- | --- | --- |
| Time-Warp, Interval Law, & consensus | Single-clock `MSys` obeys `val1 W n = valBase (ticks W n)`; every multi-clock `MSys` vertex flips `≤ 2` times (`≤ 2 · card V` active changes globally) and no two infinite clocks render opposite provability verdicts | [statement](comparator/Challenge.lean#L18-L30 "lean:Headline.interval_law_timewarp_and_consensus") / [proof](comparator/Solution.lean#L23-L35 "lean:Headline.interval_law_timewarp_and_consensus") |
| Sharp `MGSys` ceiling & sync dichotomy | General Boolean `MGSys` has sharp active-change ceiling `if n = 0 then 0 else k * (n + 1)` attained for every `(n, k)` on infinite clocks; two infinite clocks satisfy `W₀ ≠ W₁` iff some bimodal `MSys` flips its limit relative to synchronized `W₀` | [statement](comparator/Challenge.lean#L44-L61 "lean:Headline.mgsys_sharp_ceiling_and_sync_dichotomy") / [proof](comparator/Solution.lean#L51-L68 "lean:Headline.mgsys_sharp_ceiling_and_sync_dichotomy") |
| Operational Quantum Singleton & gap | Bipartite purity symmetry and no-cloning derive `2 * d - 1 ≤ n` directly from `(d - 1)`-site reference decoupling; unknown-skew gap vanishes iff `d = n ∧ Odd n` (classical majority), while Singleton forces gap `≥ d - 1` for `d ≥ 2` | [statement](comparator/Challenge.lean#L76-L97 "lean:Headline.operational_quantum_singleton_and_gap") / [proof](comparator/Solution.lean#L124-L145 "lean:Headline.operational_quantum_singleton_and_gap") |
| `[[5,1,3]]` HaPPY 3-phase RG flow | `happyRG x = (5/2) x³ - (3/2) x⁵` has critical point `√(2/3)` opening a macroscopic depolarizing phase of width `2√(2/3) - 1 > 3/5`, contrasting with the zero-width cliff of 5-clock classical majority | [statement](comparator/Challenge.lean#L104-L119 "lean:Headline.happy513_rg_three_phases") / [proof](comparator/Solution.lean#L166-L181 "lean:Headline.happy513_rg_three_phases") |

Additional results proved across the 24 library modules:

- **Arithmetical realization & schedule repair**: compiles letterless-clock `MSys` into arithmetical fixed-point sentence families via `Incomplete` (realizing Vacuum Ignition, Hole Catalysis `+3`, and Hole Rebound `-4`), compresses fair functional-graph schedules to two letterless clocks, and proves exact twist-parity failure minima on cycles ([`Parallaxis/Arith.lean`](Parallaxis/Arith.lean), [`Parallaxis/RepairRing.lean`](Parallaxis/RepairRing.lean)).
- **Endogenous clocks & vacuum immunity**: mutual clocking forces a 100% rigidity-vs.-freeze dichotomy (mutual starvation for two Gödel sentences), and universal vacuum immunity reduces to three minimal `Con(T)` probes ([`Parallaxis/Endogenous.lean`](Parallaxis/Endogenous.lean)).
- **Quantified schism & 2D Heyting parallax**: two-variable `QFm` `parity` shatters infinite-clock consensus ([`Parallaxis/Schism.lean`](Parallaxis/Schism.lean)); on 2D Heyting–GL frames, flatness preserves the 2-flip Interval Law while ruler-locked sawtooth frames let the Gödel sentence flip `N` times, and fork masks match `Incomplete.CheckerStack.fits` ([`Parallaxis/Heyting.lean`](Parallaxis/Heyting.lean), [`Parallaxis/ForkOrder.lean`](Parallaxis/ForkOrder.lean)).
- **Exact `[[5,1,3]]` HaPPY channels & i.i.d. Bernoulli tree ensemble**: exact bulk channels for all 32 single-block freeze subsets, 243-pattern 3-channel simplex closure, 125-clock simultaneous three-zone stratification, and exact ensemble-average channel/Choi convergence under independent Bernoulli(`p`) leaf freezes contrasted against globally correlated trees ([`Parallaxis/QuantumNoCloning.lean`](Parallaxis/QuantumNoCloning.lean), [`Parallaxis/QuantumRadial.lean`](Parallaxis/QuantumRadial.lean)).

## Scope Notes

- Arithmetical realization ([`Parallaxis/Arith.lean`](Parallaxis/Arith.lean)) applies to **letterless** clock-axiom formulas and compares separately compiled sentence families across clock assignments; the quantified `QFm` schism ([`Parallaxis/Schism.lean`](Parallaxis/Schism.lean)) is a separate level-semantic result on `ℕ`.
- Infinite-depth HaPPY tree limits ([`Parallaxis/QuantumRadial.lean`](Parallaxis/QuantumRadial.lean)) establish **ensemble-average** channel and normalized Choi convergence under independent Bernoulli(`p`) boundary freezes; no samplewise or almost-sure convergence is claimed.

## Documentation

- [Multi-Clock Dynamics, Rigidity, and Synchronization](docs/clocks-and-rigidity.md) — Time-Warp, Sound Pacman Rigidity, `Descent` defects, multi-clock Interval Law, consensus, sharp `MGSys` optimality, `parallaxis_tfae`, and `2t + 1` majority clock-skew recovery.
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
| [`Parallaxis/Schism.lean`](Parallaxis/Schism.lean), [`Heyting.lean`](Parallaxis/Heyting.lean), [`Fork.lean`](Parallaxis/Fork.lean), [`TraceLaw.lean`](Parallaxis/TraceLaw.lean), [`ForkOrder.lean`](Parallaxis/ForkOrder.lean) | `QFm` infinite-clock schism, 2D Heyting–GL frames, sawtooth oscillation, fork trace laws & `CheckerStack` order |
| [`Parallaxis/QuantumGap.lean`](Parallaxis/QuantumGap.lean), [`QuantumChannel.lean`](Parallaxis/QuantumChannel.lean), [`QuantumNoCloning.lean`](Parallaxis/QuantumNoCloning.lean), [`QuantumRadial.lean`](Parallaxis/QuantumRadial.lean) | Singleton gap, Choi certificates, ADH decoupling, operational no-cloning Singleton bound, `[[5,1,3]]` HaPPY channels & radial RG flow |
| [`comparator/`](comparator/Challenge.lean) | Independent Comparator challenge and solution modules |
| [`experiments/`](experiments/single_clock.py) | Standalone Python/NumPy scan and quantum falsification testbeds |

## Building and Verification

Requires a Nix development shell (or Lean matching [`lean-toolchain`](lean-toolchain)):

```nu
nix develop -c lake build Parallaxis Headlines
nix develop -c math-docs check --built
nix develop -c math-verify
nix flake check
```

To run the standalone numerical scans and quantum testbeds:

```nu
nu tasks.nu experiments
nu tasks.nu quantum
nu tasks.nu radial
```
