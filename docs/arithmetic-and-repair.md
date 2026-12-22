# Arithmetical Realization, Schedule Repair, and Endogenous Clocks

Multi-clock `MSys` dynamics driven by letterless clock axioms compile directly into arithmetical fixed-point sentences via [`Incomplete`](https://github.com/typhdotcom/incomplete), functional-graph schedules compress to two letterless clocks with exact cycle repair costs, and closing a system into an endogenous mutual-clocking universe produces an exact rigidity-versus-starvation dichotomy.

## Arithmetical realization and schedule repair

<!-- finding:arithmetical_realization_and_repair -->

Via `Incomplete` (de Jongh–Sambin and letterless Solovay), every multi-clock
`MSys` with letterless clock axioms compiles into arithmetical fixed-point
sentence families realizing Vacuum Ignition, Hole Catalysis (`+3`), and Hole
Rebound (`-4`); on functional graphs and cycles, fair schedules compress to
two letterless clocks and attain the exact twist-parity failure minimum
`r * (twists mod 2)` in arithmetic.

<!-- /finding -->

In [`Parallaxis/Arith.lean`](../Parallaxis/Arith.lean), every `MSys V E C` equipped with letterless modal clock axioms `ax : C → Incomplete.Modal` compiles via `Incomplete.Modal.solve` (de Jongh–Sambin) and `Incomplete.Obj.Letterless` (letterless Solovay) into an `ax`-indexed family `arithSol S ax T` inside any environment satisfying `env.WF`, `natEnv ≤ env`, `TablesFor env T`, `Provable env dneS`, and (for transfer theorems) `HaltsSound env`. The realized sentences provably satisfy the `(S, ax)` fixed-point equations ([`arith_satisfies_eqs`](../Parallaxis/Arith.lean#L488-L492 "lean:Parallaxis.Arith.arith_satisfies_eqs")), and in [`Parallaxis/ArithWitnesses.lean`](../Parallaxis/ArithWitnesses.lean) comparing re-solved families across clock-axiom assignments realizes Vacuum Ignition ([`arith_vacuum_ignition`](../Parallaxis/ArithWitnesses.lean#L165-L181 "lean:Parallaxis.Arith.arith_vacuum_ignition")), Sound Hole Catalysis `+3` ([`arith_sound_hole_catalysis`](../Parallaxis/ArithWitnesses.lean#L318-L324 "lean:Parallaxis.Arith.arith_sound_hole_catalysis")), and Sound Hole Rebound `-4` ([`arith_sound_hole_rebound`](../Parallaxis/ArithWitnesses.lean#L331-L337 "lean:Parallaxis.Arith.arith_sound_hole_rebound")).

In [`Parallaxis/Repair.lean`](../Parallaxis/Repair.lean) and [`Parallaxis/RepairSystem.lean`](../Parallaxis/RepairSystem.lean), functional-graph schedules (one outgoing edge per vertex) compress to two letterless clock axioms (`⊤` and `¬□^D ⊥`), preserving semantic limits and full-clock provability in arithmetic even for non-letterless input clocks ([`arithmetic_compression`](../Parallaxis/RepairSystem.lean#L186-L194 "lean:Parallaxis.Repair.Graph.arithmetic_compression")). Across [`Parallaxis/CycleRepair.lean`](../Parallaxis/CycleRepair.lean), [`RepairPrice.lean`](../Parallaxis/RepairPrice.lean), and [`RepairRing.lean`](../Parallaxis/RepairRing.lean), erasing boxes on a cycle with `W` twists and `S` surviving twists leaves `W - 2S` failed equations; the least period admitting an odd-twist block of length `n` is the 2-primary part `2 ^ n.factorization 2` ([`period_floor`](../Parallaxis/RepairPrice.lean#L44-L45 "lean:Parallaxis.Repair.Cycle.period_floor")), and for spatially periodic blocks of length `k` (`N = r * k`), [`arithmetic_optimum`](../Parallaxis/RepairRing.lean#L114-L124 "lean:Parallaxis.Repair.Cycle.arithmetic_optimum") attains the exact minimum `r * (twists mod 2)` in arithmetic. The ring lower bound, 2-clock periodic attainment, and 2-primary period floor `2 ^ n.factorization 2` are independently verified through [`Headline.cycle_repair_optimum_and_period_floor`](../comparator/Solution.lean#L147-L166 "lean:Headline.cycle_repair_optimum_and_period_floor").

## Endogenous mutual clocking and catalytic vacuum immunity

<!-- finding:endogenous_clocks -->

Under endogenous mutual clocking of two single-clock systems, each side either
stays 100% rigid (if the partner's clock vertex limits to `true`) or freezes
at a finite snapshot (mutual starvation for two Gödel sentences); for bimodal
vacuums, universal immunity against all clock pairs is equivalent to surviving
three minimal `Con(T)` probes.

<!-- /finding -->

In [`Parallaxis/Endogenous.lean`](../Parallaxis/Endogenous.lean), dropping exogenous clocks and letting two single-clock systems `(A, outA)` and `(B, outB)` clock each other preserves the 2-flip Interval Law and forces [`mutual_rigidity_dichotomy`](../Parallaxis/Endogenous.lean#L223-L235 "lean:Parallaxis.mutual_rigidity_dichotomy"): `A` is 100% rigid whenever `B`'s output limits to `true`, and otherwise freezes at a finite snapshot. Two solo-`true` Gödel sentences succeed under one-way clocking yet deadlock at frame `0` under mutual clocking ([`mutual_starvation_witness`](../Parallaxis/Endogenous.lean#L285-L292 "lean:Parallaxis.mutual_starvation_witness")). On a connected 3-vertex bimodal system, [`logical_reciprocity`](../Parallaxis/Endogenous.lean#L488-L493 "lean:Parallaxis.logical_reciprocity") shows one-way clocking ignites only the recipient while mutual clocking ignites both sides.

Flipping `parallaxis_tfae` to system-side immunity, [`vacuumImmune_tfae`](../Parallaxis/Endogenous.lean#L601-L612 "lean:Parallaxis.vacuumImmune_tfae") proves a 4-way equivalence: a bimodal `MSys` stays dead (`stabM = 0`) across *every* clock pair `(W₀, W₁)` if and only if it survives the three minimal `Con(T)` probes `(fullClock, fullClock)`, `(fullClock, skipClock {0})`, and `(skipClock {0}, fullClock)`. Mutual rigidity/starvation and three-probe vacuum immunity are independently verified through [`Headline.endogenous_mutual_clocking_and_vacuum_immunity`](../comparator/Solution.lean#L225-L249 "lean:Headline.endogenous_mutual_clocking_and_vacuum_immunity").
