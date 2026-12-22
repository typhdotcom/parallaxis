import Parallaxis
import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "parallaxis"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"parallaxis\",\"targetOrigin\":\"parallaxis\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `parallaxis

#docs (Manual) parallaxisDoc "Multi-clock provability dynamics and quantum clock error correction" :=
:::::::
:::theorem "timewarp_interval_consensus" (lean := "Parallaxis.MSys.val_timeWarp, Parallaxis.MSys.limit_eq_of_isInfinite, Parallaxis.MSys.defect_stabField_nonneg, Parallaxis.MSys.card_changes_le_two, Parallaxis.MSys.card_activeChanges_le_two_mul, Parallaxis.MSys.infinite_clock_consensus, Headline.interval_law_timewarp_and_consensus")
Single-clock systems obey exact Mostowski-collapse Time-Warp (infinite clocks
preserve limits and holes identically, sound base-vertex stabilization defects
are nonnegative), while arbitrary finite multi-clock conjunctive systems
satisfy the 2-flip per-vertex Interval Law, the `2 * |V|` active-change
ceiling, and disjoint infinite-clock consensus.
:::

:::theorem "mgsys_and_sync_dichotomy" (lean := "Parallaxis.MGSys.card_activeChanges_le_sharp, Parallaxis.mgsys_attains_sharp_bound, Parallaxis.parallaxis_tfae, Parallaxis.vacuumIgnition_iff_firstTick_ne, Parallaxis.majEncode_exact_recovery, Parallaxis.majEncode_freezes_at_threshold, Headline.mgsys_sharp_ceiling_and_sync_dichotomy") (uses := "timewarp_interval_consensus")
General Boolean multi-clock systems `MGSys` satisfy the parameterwise-sharp
ceiling `if |V| = 0 then 0 else |C| * (|V| + 1)` attained for every `(n, k)`
on infinite clocks; for infinite clock pairs `(W₀, W₁)`, `W₀ ≠ W₁` is
equivalent to limit flips, hole shifts, and exceeding `|V| + 1` active
changes; vacuum ignition holds iff `firstTick W₀ ≠ firstTick W₁`; and
`2t + 1` majority encoding recovers exact traces up to `t` rogue clocks while
freezing at `t + 1` frozen clocks.
:::

:::theorem "arithmetical_realization_and_repair" (lean := "Parallaxis.Arith.arith_satisfies_eqs, Parallaxis.Arith.arith_vacuum_ignition, Parallaxis.Arith.arith_sound_hole_catalysis, Parallaxis.Arith.arith_sound_hole_rebound, Parallaxis.Repair.Graph.arithmetic_compression, Parallaxis.Repair.Cycle.period_floor, Parallaxis.Repair.Cycle.arithmetic_optimum, Headline.cycle_repair_optimum_and_period_floor") (uses := "timewarp_interval_consensus")
Via `Incomplete` (de Jongh–Sambin and letterless Solovay), every multi-clock
`MSys` with letterless clock axioms compiles into arithmetical fixed-point
sentence families realizing Vacuum Ignition, Hole Catalysis (`+3`), and Hole
Rebound (`-4`); on functional graphs and cycles, fair schedules compress to
two letterless clocks and attain the exact twist-parity failure minimum
`r * (twists mod 2)` in arithmetic.
:::

:::theorem "endogenous_clocks" (lean := "Parallaxis.mutual_rigidity_dichotomy, Parallaxis.mutual_starvation_witness, Parallaxis.logical_reciprocity, Parallaxis.vacuumImmune_tfae, Headline.endogenous_mutual_clocking_and_vacuum_immunity") (uses := "mgsys_and_sync_dichotomy")
Under endogenous mutual clocking of two single-clock systems, each side either
stays 100% rigid (if the partner's clock vertex limits to `true`) or freezes
at a finite snapshot (mutual starvation for two Gödel sentences); for bimodal
vacuums, universal immunity against all clock pairs is equivalent to surviving
three minimal `Con(T)` probes.
:::

:::theorem "schism_and_heyting_parallax" (lean := "Parallaxis.Schism.holds_parity_nat, Parallaxis.Schism.infinite_clock_schism, Parallaxis.Heyting.parallaxFrame5_rulerLock, Parallaxis.Heyting.rulerLocked_bimodal_ignition, Parallaxis.Heyting.flat_heyting_card_chainChanges_le_two, Parallaxis.Heyting.sawtooth_shatters_interval_law, Parallaxis.Heyting.HFrame.crossed_iff_allTraces, Headline.quantified_schism_and_heyting_interval_dichotomy") (uses := "timewarp_interval_consensus")
In two-variable quantified provability logic `QFm`, `parity` shatters
infinite-clock consensus between `oddClock` and `evenPosClock`; on 2D
Heyting–GL frames with `(□_i, □_c)`, ruler-locked frames still exhibit spatial
parallax, flatness preserves the 2-flip Interval Law, and nonflat ruler-locked
sawtooth frames let the Gödel sentence flip `N` times while crossed laws
characterize full trace freedom on finite frames.
:::

:::theorem "quantum_singleton_and_happy513" (lean := "Parallaxis.Quantum.quantum_singleton_from_no_cloning, Parallaxis.unknownGapWidth_eq_zero_iff, Parallaxis.quantum_singleton_forces_gap, Parallaxis.Quantum.adh_refDecoupled_all_sites, Parallaxis.Quantum.rep3_sharp_cliff_all_quantum_states, Parallaxis.Quantum.happy513_three_phase_channels, Parallaxis.Quantum.happy513_unconditional_three_zone_separation, Headline.operational_quantum_singleton_and_gap") (uses := "mgsys_and_sync_dichotomy")
Bipartite purity symmetry and complementary no-cloning derive the Quantum
Singleton bound `2 * d - 1 ≤ n` directly from `(d - 1)`-site reference
decoupling, forcing a positive unknown-skew ambiguity gap for every `d ≥ 2`
(in contrast to the 3-qubit bit-flip sharp cliff); on the exact 5-qubit
`[[5,1,3]]` HaPPY code, all 32 boundary freeze subsets yield exact bulk
channels unconditionally separating freeze, non-pure stretched horizon, and
coherent tick.
:::

:::theorem "radial_happy_rg_phases" (lean := "Parallaxis.Quantum.happyBulkStep_cone_closed, Parallaxis.Quantum.radial125_simultaneous_three_zones, Parallaxis.Quantum.happyRG_critical_point, Parallaxis.Quantum.happyRG_three_thermodynamic_phases, Parallaxis.Quantum.iidHappyTreeChannel_eq_simplexChan, Parallaxis.Quantum.iidHappyTreeChannel_three_thermodynamic_phases, Parallaxis.Quantum.correlatedTree_negative_control, Headline.happy513_rg_three_phases") (uses := "quantum_singleton_and_happy513")
Under multi-layer radial HaPPY contraction, the 3-channel simplex is exactly
closed across all 243 patterns, a 125-clock depth-3 tree simultaneously hosts
frozen rind, mixed stretched horizon, and coherent core, and the i.i.d.
Bernoulli(`p`) ensemble-averaged channel obeys the exact scalar RG flow
`happyRG x = (5/2) x³ - (3/2) x⁵` with unstable critical point `√(2/3)` and a
macroscopic depolarizing phase of width `> 3/5`, contrasting with both
5-clock majority and globally correlated trees.
:::
:::::::
