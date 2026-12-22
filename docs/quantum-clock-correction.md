# Quantum Clock Error Correction and Radial HaPPY RG Flow

Lifting the classical `2 * t + 1` majority clock-skew threshold into quantum error-correcting codes replaces a sharp cliff with a forced ambiguity gap: no-cloning derives the Quantum Singleton bound `2 * d - 1 ≤ n` directly from reference decoupling, opening a non-unitary stretched-horizon phase that expands into a macroscopic thermodynamic phase under multi-layer radial `[[5,1,3]]` HaPPY renormalization.

## Operational no-cloning, Quantum Singleton bound, and single-block `[[5,1,3]]` channels

<!-- finding:quantum_singleton_and_happy513 -->

Bipartite purity symmetry and complementary no-cloning derive the Quantum
Singleton bound `2 * d - 1 ≤ n` directly from `(d - 1)`-site reference
decoupling, forcing a positive unknown-skew ambiguity gap for every `d ≥ 2`
(in contrast to the 3-qubit bit-flip sharp cliff); on the exact 5-qubit
`[[5,1,3]]` HaPPY code, all 32 boundary freeze subsets yield exact bulk
channels unconditionally separating freeze, non-pure stretched horizon, and
coherent tick.

<!-- /finding -->

In [`Parallaxis/QuantumGap.lean`](../Parallaxis/QuantumGap.lean), for a block code of length `n` and distance `d` (`1 ≤ d ≤ n`), unknown-skew decoding has ambiguity gap width `n - 2 * ⌊(d - 1)/2⌋ - 1`, which vanishes iff `d = n ∧ Odd n` ([`unknownGapWidth_eq_zero_iff`](../Parallaxis/QuantumGap.lean#L215-L216 "lean:Parallaxis.unknownGapWidth_eq_zero_iff"), uniquely recovering `2 * t + 1` majority), whereas the Quantum Singleton bound `2 * d - 1 ≤ n` forces a gap of width at least `d - 1` for every `d ≥ 2` ([`quantum_singleton_forces_gap`](../Parallaxis/QuantumGap.lean#L266-L268 "lean:Parallaxis.quantum_singleton_forces_gap")).

In [`Parallaxis/QuantumChannel.lean`](../Parallaxis/QuantumChannel.lean), normalized Choi states over [`Anamnesis`](https://github.com/typhdotcom/anamnesis)`.Density` certify faithfulness (`choiState Φ = choiState Ψ ↔ Φ = Ψ`), isometric purity, universal depolarizing separation, and exact 3-qutrit Almheiri–Dong–Harlow reference decoupling on all three sites ([`adh_refDecoupled_all_sites`](../Parallaxis/QuantumChannel.lean#L454-L460 "lean:Parallaxis.Quantum.adh_refDecoupled_all_sites")) paired with a fixed-tick unrecoverable negative control (`d10ControlV`).

In [`Parallaxis/QuantumNoCloning.lean`](../Parallaxis/QuantumNoCloning.lean):

- **Operational Quantum Singleton bound**: bipartite purity symmetry (`Tr(ρ_A²) = Tr(ρ_B²)`) and complementary no-cloning prove [`quantum_singleton_from_no_cloning`](../Parallaxis/QuantumNoCloning.lean#L325-L330 "lean:Parallaxis.Quantum.quantum_singleton_from_no_cloning") (`2 * d - 1 ≤ n`) directly from `(d - 1)`-site reference decoupling, discharging the coding bound assumption without external coding theory.
- **Bit-flip sharp cliff vs. HaPPY three-phase channel**: the 3-qubit bit-flip code achieves a zero-gap sharp cliff across all 8 freeze patterns for every quantum state ([`rep3_sharp_cliff_all_quantum_states`](../Parallaxis/QuantumNoCloning.lean#L727-L733 "lean:Parallaxis.Quantum.rep3_sharp_cliff_all_quantum_states")) precisely because single-site `Z₀` leaks logical `Z` (violating reference decoupling). By contrast, the exact 5-qubit `[[5,1,3]]` HaPPY encoder with transversal Clifford tick `K = S H` yields exact induced bulk channels for all 32 freeze subsets ([`happy513_three_phase_channels`](../Parallaxis/QuantumNoCloning.lean#L2299-L2305 "lean:Parallaxis.Quantum.happy513_three_phase_channels"): `k ≤ 1 ↦ conjMap K`, `k = 2 ↦ (1/4) • conjMap K + (3/4) • D`, `k = 3 ↦ (1/4) • conjMap 1 + (3/4) • D`, `k ≥ 4 ↦ conjMap 1`), unconditionally separating exact freeze, strictly non-pure stretched-horizon channels, and coherent tick ([`happy513_unconditional_three_zone_separation`](../Parallaxis/QuantumNoCloning.lean#L2558-L2562 "lean:Parallaxis.Quantum.happy513_unconditional_three_zone_separation")).

The operational no-cloning derivation of the Quantum Singleton bound and the classical/quantum gap dichotomy are independently verified through [`Headline.operational_quantum_singleton_and_gap`](../comparator/Solution.lean#L391-L412 "lean:Headline.operational_quantum_singleton_and_gap").

## Multi-layer radial HaPPY trees and exact infinite-depth RG phases

<!-- finding:radial_happy_rg_phases -->

Under multi-layer radial HaPPY contraction, the 3-channel simplex is exactly
closed across all 243 patterns, a 125-clock depth-3 tree simultaneously hosts
frozen rind, mixed stretched horizon, and coherent core, and the i.i.d.
Bernoulli(`p`) ensemble-averaged channel obeys the exact scalar RG flow
`happyRG x = (5/2) x³ - (3/2) x⁵` with unstable critical point `√(2/3)` and a
macroscopic depolarizing phase of width `> 3/5`, contrasting with both
5-clock majority and globally correlated trees.

<!-- /finding -->

In [`Parallaxis/QuantumRadial.lean`](../Parallaxis/QuantumRadial.lean), lifting `happyBulkStep` to arbitrary-depth radial `[[5,1,3]]` trees (`5^L` boundary clocks) establishes:

- **Exact 243-pattern cone closure**: [`happyBulkStep_cone_closed`](../Parallaxis/QuantumRadial.lean#L2520-L2522 "lean:Parallaxis.Quantum.happyBulkStep_cone_closed") proves the 3-channel simplex `a • conjMap K + b • conjMap 1 + (1 - a - b) • D` is exactly closed under `happyBulkStep` with universal 5-linear polynomial `happyPoly`.
- **125-clock simultaneous stratification**: [`radial125_simultaneous_three_zones`](../Parallaxis/QuantumRadial.lean#L3122-L3139 "lean:Parallaxis.Quantum.radial125_simultaneous_three_zones") exhibits one common depth-3 boundary tree simultaneously realizing exact freeze at the outer rind (`r = 2`), mixed non-pure stretched horizon at `r = 1`, and coherent tick at the deep core (`r = 0`), while every internal encoded wire marginal remains identically `I / 2`.
- **Three-phase RG flow and i.i.d. Bernoulli ensemble limits**: the homogeneous scalar RG map `happyRG x = (5/2) x³ - (3/2) x⁵` has unstable critical point `x_* = √(2/3)` ([`happyRG_critical_point`](../Parallaxis/QuantumRadial.lean#L3629-L3634 "lean:Parallaxis.Quantum.happyRG_critical_point")), dividing `p ∈ [0, 1]` into coherent bulk time (`p < 1 - √(2/3)`), a macroscopic depolarizing stretched-horizon phase of width `2√(2/3) - 1 > 3/5`, and frozen bulk (`p > √(2/3)`) ([`happyRG_three_thermodynamic_phases`](../Parallaxis/QuantumRadial.lean#L3685 "lean:Parallaxis.Quantum.happyRG_three_thermodynamic_phases")). Under independent Bernoulli(`p`) boundary freezes, [`iidHappyTreeChannel_eq_simplexChan`](../Parallaxis/QuantumRadial.lean#L3859-L3860 "lean:Parallaxis.Quantum.iidHappyTreeChannel_eq_simplexChan") identifies the depth-`L` ensemble-averaged channel with `simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)` and [`iidHappyTreeChannel_three_thermodynamic_phases`](../Parallaxis/QuantumRadial.lean#L3957 "lean:Parallaxis.Quantum.iidHappyTreeChannel_three_thermodynamic_phases") proves ensemble-average channel and normalized Choi convergence across all three open phases and the stationary critical boundary (ensemble average only; no samplewise assertion is claimed). [`correlatedTree_negative_control`](../Parallaxis/QuantumRadial.lean#L4176 "lean:Parallaxis.Quantum.correlatedTree_negative_control") proves independence is load-bearing by constructing a globally correlated law with identical one-leaf marginals `p` that stays stuck at `simplexChan (1 - p) p` for every depth `L`.

The 32-pattern single-block `[[5,1,3]]` channels, exact depth-`L` i.i.d. Bernoulli(`p`) tree channel convergence across all three phases, and contrast with 5-clock classical majority are independently verified through [`Headline.happy513_rg_three_phases`](../comparator/Solution.lean#L433-L456 "lean:Headline.happy513_rg_three_phases").
