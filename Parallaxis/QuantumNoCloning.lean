module

public import Parallaxis.QuantumChannel

/-!
# Operational Quantum Singleton Bound from No-Cloning, Bit-Flip Separation, and Exact `[[5,1,3]]` HaPPY Channels

This module closes the operational gap between `QuantumGap.lean` (combinatorial
consequences of the Quantum Singleton inequality `2 * d - 1 ≤ n`) and
`QuantumChannel.lean` (conditional three-zone separation assuming a mixed
horizon channel):

1. **Operational No-Cloning & Quantum Singleton Bound (`purity_traceRight_eq_traceLeft`,
   `no_complementary_decoupling`, `quantum_singleton_from_no_cloning`,
   `operational_quantum_singleton_forces_gap`)**:
   - Proves purely algebraically that for any pure bipartite state
     `|Ψ⟩ ∈ ℋ_A ⊗ ℋ_B`, the two reduced states have identical purity:
     `Tr(ρ_A²) = Tr(ρ_B²)`.
   - Deduces **complementary no-cloning**: no pure tripartite state
     `|Ψ_{RAB}⟩` with `ρ_R = I / |ι_R|` (`2 ≤ |ι_R|`) can simultaneously
     decouple both `A` and `B` from `R` (`ρ_{RA} = ρ_R ⊗ ρ_A` and
     `ρ_{RB} = ρ_R ⊗ ρ_B`).
   - Derives the **Quantum Singleton bound `2 * d - 1 ≤ n`** directly from
     no-cloning for any `n`-site isometric quantum encoder `V` satisfying exact
     `(d - 1)`-site reference decoupling, feeding straight into
     `QuantumGap.quantum_singleton_forces_gap` with zero assumed coding bounds.

2. **Commuting-Clock vs. Holographic Separation (`rep3_sharp_cliff_all_quantum_states`,
   `rep3_not_decoupled_site0`)**:
   - Formalizes the 3-qubit bit-flip isometry `rep3V` (`|0⟩ ↦ |000⟩`,
     `|1⟩ ↦ |111⟩`) and its 4-Kraus syndrome recovery channel `rep3Recovery`.
   - Proves that for the commuting transversal tick `X ⊗ X ⊗ X`, **every**
     quantum density matrix undergoes a **zero-gap sharp cliff**:
     `frozen.card ≤ 1` yields exact `conjMap pauliX` and `2 ≤ frozen.card`
     yields exact `conjMap 1`.
   - Proves that `rep3V` bypasses `quantum_singleton_from_no_cloning` precisely
     because single-site `Z₀` is already logical `Z` and site `0` fails
     reference decoupling (`¬ DecoupledOnSites rep3V {0}`).

3. **Exact `[[5,1,3]]` HaPPY Code & Unconditional Three-Zone Separation**:
   - Formalizes the exact 5-qubit `[[5,1,3]]` HaPPY encoder `happyV`, proves
     isometry, exact 16-syndrome Knill–Laflamme conditions, CPTP recovery
     `happyRecovery`, and transversal Clifford tick `K = S H` intertwining
     (`K^{\otimes 5} * happyV = happyV * (-K)`).
   - Proves the exact induced bulk channel for all 32 boundary freeze subsets
     `frozen : Finset (Fin 5)`:
     - `frozen.card ≤ 1` → exact `conjMap cliffordK`;
     - `frozen.card = 2` → exact `(1/4) • conjMap cliffordK + (3/4) • depolChannel Bool`;
     - `frozen.card = 3` → exact `(1/4) • conjMap 1 + (3/4) • depolChannel Bool`;
     - `frozen.card ≥ 4` → exact `conjMap 1`.
   - Discharges all assumptions of `three_zone_channel_separation` unconditionally
     on the actual `[[5,1,3]]` channels, proving non-purity of the stretched-horizon
     Choi state while preserving the maximally mixed internal wire marginal `I / 2`.
-/

@[expose] public section

open Matrix Anamnesis
open scoped ComplexOrder Kronecker

namespace Parallaxis
namespace Quantum

/-! ### Section 1: Operational No-Cloning & Quantum Singleton Bound -/

section NoCloning

/-- Left reduced density matrix `ρ_A = Tr_B(|ψ⟩⟨ψ|)` of a bipartite vector `ψ : ιA × ιB → ℂ`. -/
def pureMargLeft {ιA ιB : Type} [Fintype ιB] (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ :=
  Matrix.of fun a a' => ∑ b : ιB, ψ (a, b) * star (ψ (a', b))

/-- Right reduced density matrix `ρ_B = Tr_A(|ψ⟩⟨ψ|)` of a bipartite vector `ψ : ιA × ιB → ℂ`. -/
def pureMargRight {ιA ιB : Type} [Fintype ιA] (ψ : ιA × ιB → ℂ) : Matrix ιB ιB ℂ :=
  Matrix.of fun b b' => ∑ a : ιA, ψ (a, b) * star (ψ (a, b'))

/-- **Bipartite Purity Symmetry.** For any pure bipartite state `|ψ⟩ ∈ ℋ_A ⊗ ℋ_B`,
the two reduced states have identical purity `Tr(ρ_A²) = Tr(ρ_B²)`. -/
theorem purity_traceRight_eq_traceLeft {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (ψ : ιA × ιB → ℂ) :
    (pureMargLeft ψ * pureMargLeft ψ).trace = (pureMargRight ψ * pureMargRight ψ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureMargLeft, pureMargRight,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ a : ιA, ∑ a' : ιA, ∑ b' : ιB, ∑ b : ιB,
        ψ (a, b) * star (ψ (a', b)) * (ψ (a', b') * star (ψ (a, b')))
      = ∑ a : ιA, ∑ b' : ιB, ∑ a' : ιA, ∑ b : ιB,
          ψ (a, b) * star (ψ (a', b)) * (ψ (a', b') * star (ψ (a, b'))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b' : ιB, ∑ a : ιA, ∑ a' : ιA, ∑ b : ιB,
          ψ (a, b) * star (ψ (a', b)) * (ψ (a', b') * star (ψ (a, b'))) := Finset.sum_comm
    _ = ∑ b' : ιB, ∑ a : ιA, ∑ b : ιB, ∑ a' : ιA,
          ψ (a, b) * star (ψ (a', b)) * (ψ (a', b') * star (ψ (a, b'))) := by
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b' : ιB, ∑ b : ιB, ∑ a : ιA, ∑ a' : ιA,
          ψ (a, b) * star (ψ (a', b)) * (ψ (a', b') * star (ψ (a, b'))) := by
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = ∑ b : ιB, ∑ b' : ιB, ∑ a' : ιA, ∑ a : ιA,
          ψ (a, b) * star (ψ (a, b')) * (ψ (a', b') * star (ψ (a', b))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => by ring

private theorem pureMargRight_trace {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (ψ : ιA × ιB → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (pureMargRight ψ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureMargRight, Matrix.of_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have h : ∑ p : ιA × ιB, ψ p * star (ψ p) = ∑ p : ιA × ιB, star (ψ p) * ψ p :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [h]
  exact hnorm

private theorem pureMargRight_isHermitian {ιA ιB : Type} [Fintype ιA]
    (ψ : ιA × ιB → ℂ) : (pureMargRight ψ).IsHermitian := by
  ext b b'
  simp only [Matrix.conjTranspose_apply, pureMargRight, Matrix.of_apply, star_sum, star_mul',
    star_star]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem trace_sq_ne_zero_of_hermitian_trace_one {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℂ) (hH : M.IsHermitian) (htr : M.trace = 1) :
    (M * M).trace ≠ 0 := by
  have hre : ((M * M).trace).re = ∑ i : ι, ∑ j : ι, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = star (M i j) := by
      have := congrFun (congrFun hH j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hji, Complex.star_def]
    simp [Complex.mul_re, sq]
  have hnonneg : ∀ i j : ι, 0 ≤ (M i j).re ^ 2 + (M i j).im ^ 2 := fun i j => by positivity
  have htr_re : ∑ i : ι, (M i i).re = 1 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  have hex : ∃ i₀ : ι, (M i₀ i₀).re ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : ι, (M i i).re = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos_term : 0 < (M i₀ i₀).re ^ 2 + (M i₀ i₀).im ^ 2 := by
    have h1 : 0 < (M i₀ i₀).re ^ 2 := sq_pos_of_ne_zero hi₀
    have h2 : 0 ≤ (M i₀ i₀).im ^ 2 := sq_nonneg _
    linarith
  have hge_row : (M i₀ i₀).re ^ 2 + (M i₀ i₀).im ^ 2 ≤
      ∑ j : ι, ((M i₀ j).re ^ 2 + (M i₀ j).im ^ 2) :=
    Finset.single_le_sum (fun j _ => hnonneg i₀ j) (Finset.mem_univ i₀)
  have hge_all : (∑ j : ι, ((M i₀ j).re ^ 2 + (M i₀ j).im ^ 2)) ≤
      ∑ i : ι, ∑ j : ι, ((M i j).re ^ 2 + (M i j).im ^ 2) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ i₀)
  intro hzero
  have hre0 : ((M * M).trace).re = 0 := by rw [hzero]; simp
  linarith

private theorem trace_uniform_sq (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ((Density.uniform ι).val * (Density.uniform ι).val).trace = (Fintype.card ι : ℂ)⁻¹ := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  simp only [Density.uniform_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp [hc]

/-- **Complementary No-Cloning Theorem.**
No pure tripartite state `|ψ⟩ ∈ ℋ_R ⊗ ℋ_A ⊗ ℋ_B` with `2 ≤ |ι_R|` can
simultaneously decouple both `A` and `B` from a maximally mixed reference
`ρ_R = I / |ι_R|`. -/
theorem no_complementary_decoupling {ιR ιA ιB : Type}
    [Fintype ιR] [DecidableEq ιR] [Nonempty ιR]
    [Fintype ιA] [Fintype ιB]
    (hR : 2 ≤ Fintype.card ιR)
    (ψ : ιR × ιA × ιB → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (ρA : Matrix ιA ιA ℂ) (ρB : Matrix ιB ιB ℂ)
    (hdecA : Matrix.of (fun (p q : ιR × ιA) => ∑ b : ιB, ψ (p.1, p.2, b) * star (ψ (q.1, q.2, b))) =
      (Density.uniform ιR).val ⊗ₖ ρA)
    (hdecB : Matrix.of (fun (p q : ιR × ιB) => ∑ a : ιA, ψ (p.1, a, p.2) * star (ψ (q.1, a, q.2))) =
      (Density.uniform ιR).val ⊗ₖ ρB)
    (hρA : ρA = Matrix.of fun a a' => ∑ r : ιR, ∑ b : ιB, ψ (r, a, b) * star (ψ (r, a', b)))
    (hρB : ρB = Matrix.of fun b b' => ∑ r : ιR, ∑ a : ιA, ψ (r, a, b) * star (ψ (r, a, b'))) :
    False := by
  let ψRA_B : (ιR × ιA) × ιB → ℂ := fun p => ψ (p.1.1, p.1.2, p.2)
  let ψRB_A : (ιR × ιB) × ιA → ℂ := fun p => ψ (p.1.1, p.2, p.1.2)
  have hnorm_B : star ψRA_B ⬝ᵥ ψRA_B = 1 := by
    rw [← hnorm]
    exact Fintype.sum_equiv (Equiv.prodAssoc ιR ιA ιB)
      (fun p => star (ψRA_B p) * ψRA_B p) (fun q => star (ψ q) * ψ q) fun _ => rfl
  have hEqB : (pureMargLeft ψRA_B * pureMargLeft ψRA_B).trace =
      (pureMargRight ψRA_B * pureMargRight ψRA_B).trace :=
    purity_traceRight_eq_traceLeft ψRA_B
  have hEqA : (pureMargLeft ψRB_A * pureMargLeft ψRB_A).trace =
      (pureMargRight ψRB_A * pureMargRight ψRB_A).trace :=
    purity_traceRight_eq_traceLeft ψRB_A
  have hRA_eq : pureMargLeft ψRA_B = (Density.uniform ιR).val ⊗ₖ ρA := hdecA
  have hRB_eq : pureMargLeft ψRB_A = (Density.uniform ιR).val ⊗ₖ ρB := hdecB
  have hmargB_eq : pureMargRight ψRA_B = ρB := by
    rw [hρB]
    ext b b'
    simp only [pureMargRight, Matrix.of_apply, ψRA_B, Fintype.sum_prod_type]
  have hmargA_eq : pureMargRight ψRB_A = ρA := by
    rw [hρA]
    ext a a'
    simp only [pureMargRight, Matrix.of_apply, ψRB_A, Fintype.sum_prod_type]
  have h1 : (ρB * ρB).trace = (Fintype.card ιR : ℂ)⁻¹ * (ρA * ρA).trace := by
    rw [← hmargB_eq, ← hEqB, hRA_eq, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_uniform_sq]
  have h2 : (ρA * ρA).trace = (Fintype.card ιR : ℂ)⁻¹ * (ρB * ρB).trace := by
    rw [← hmargA_eq, ← hEqA, hRB_eq, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_uniform_sq]
  have hcomb : (ρB * ρB).trace =
      ((Fintype.card ιR : ℂ)⁻¹ * (Fintype.card ιR : ℂ)⁻¹) * (ρB * ρB).trace := by
    calc (ρB * ρB).trace
        = (Fintype.card ιR : ℂ)⁻¹ * (ρA * ρA).trace := h1
      _ = (Fintype.card ιR : ℂ)⁻¹ * ((Fintype.card ιR : ℂ)⁻¹ * (ρB * ρB).trace) := by rw [h2]
      _ = ((Fintype.card ιR : ℂ)⁻¹ * (Fintype.card ιR : ℂ)⁻¹) * (ρB * ρB).trace := by
            rw [mul_assoc]
  have hne : (ρB * ρB).trace ≠ 0 := by
    rw [← hmargB_eq]
    exact trace_sq_ne_zero_of_hermitian_trace_one (pureMargRight ψRA_B)
      (pureMargRight_isHermitian ψRA_B) (pureMargRight_trace ψRA_B hnorm_B)
  have hinv_sq : (Fintype.card ιR : ℂ)⁻¹ * (Fintype.card ιR : ℂ)⁻¹ = 1 := by
    have hmul : ((Fintype.card ιR : ℂ)⁻¹ * (Fintype.card ιR : ℂ)⁻¹ - 1) * (ρB * ρB).trace = 0 := by
      rw [sub_mul, one_mul, ← hcomb, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hne
  have hc0 : (Fintype.card ιR : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card ιR ≠ 0 by omega)
  have hsq1 : (Fintype.card ιR : ℂ) ^ 2 = 1 := by
    have := congrArg (fun z : ℂ => z * ((Fintype.card ιR : ℂ) * (Fintype.card ιR : ℂ))) hinv_sq
    field_simp [hc0] at this
    exact this.symm
  have hnat : Fintype.card ιR ^ 2 = 1 := by exact_mod_cast hsq1
  nlinarith

/-- Partition of `n`-site configurations `Fin n → ιSite` into sites in `S` and sites in `Sᶜ`. -/
def splitSiteEquiv {n : ℕ} {ιSite : Type} (S : Finset (Fin n)) :
    (Fin n → ιSite) ≃ ((i : {x : Fin n // x ∈ S}) → ιSite) × ((i : {x : Fin n // x ∉ S}) → ιSite) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp [hi]

/-- Pure encoded reference-boundary state `|Ψ_V⟩ = (I_R ⊗ V)|Φ⁺_R⟩` for an `n`-site encoder `V`. -/
noncomputable def encodedBellVec {n : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (V : Matrix (Fin n → ιSite) ιLog ℂ) : ιLog × (Fin n → ιSite) → ℂ :=
  ((1 : Matrix ιLog ιLog ℂ) ⊗ₖ V) *ᵥ bellVec ιLog

private theorem encodedBellVec_apply {n : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (V : Matrix (Fin n → ιSite) ιLog ℂ) (r : ιLog) (x : Fin n → ιSite) :
    encodedBellVec V (r, x) = ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ * V x r := by
  unfold encodedBellVec
  simp only [Matrix.mulVec, dotProduct, bellVec]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro b _ hbr; simp [Ne.symm hbr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro a _ har
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm har]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private theorem encodedBellVec_norm {n : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (V : Matrix (Fin n → ιSite) ιLog ℂ) (hV : Vᴴ * V = 1) :
    star (encodedBellVec V) ⬝ᵥ encodedBellVec V = 1 := by
  have hpos : (0 : ℝ) < Fintype.card ιLog := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ) =
      (Fintype.card ιLog : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  have hcard : (Fintype.card ιLog : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ιLog)
  rw [dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ r : ιLog, ∑ x : Fin n → ιSite,
      star (encodedBellVec V (r, x)) * encodedBellVec V (r, x) = (Fintype.card ιLog : ℂ)⁻¹ := by
    intro r
    have hv : ∑ x : Fin n → ιSite, star (V x r) * V x r = 1 := by
      have hrr := congrFun (congrFun hV r) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hrr
    calc
      ∑ x : Fin n → ιSite, star (encodedBellVec V (r, x)) * encodedBellVec V (r, x)
        = ∑ x : Fin n → ιSite, (Fintype.card ιLog : ℂ)⁻¹ * (star (V x r) * V x r) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [encodedBellVec_apply, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          have hinv : ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ = (Fintype.card ιLog : ℂ)⁻¹ := by
            rw [← mul_inv, hsq]
          rw [← Complex.star_def]
          calc
            star (V x r) * ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ *
                (((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ * V x r)
              = (((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹) * (star (V x r) * V x r) := by ring
            _ = (Fintype.card ιLog : ℂ)⁻¹ * (star (V x r) * V x r) := by rw [hinv]
      _ = (Fintype.card ιLog : ℂ)⁻¹ * ∑ x : Fin n → ιSite, star (V x r) * V x r := by
          rw [← Finset.mul_sum]
      _ = (Fintype.card ιLog : ℂ)⁻¹ := by rw [hv, mul_one]
  simp only [Pi.star_apply, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- Exact reference decoupling on site subset `S ⊆ Fin n`: tracing out `Sᶜ` from
the encoded Bell state `|Ψ_V⟩⟨Ψ_V|` leaves `(I / |ιLog|) ⊗ ρ_S`. -/
def DecoupledOnSites {n : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (V : Matrix (Fin n → ιSite) ιLog ℂ) (S : Finset (Fin n)) : Prop :=
  let e := splitSiteEquiv (ιSite := ιSite) S
  let ψ : ιLog × ((i : {x : Fin n // x ∈ S}) → ιSite) × ((i : {x : Fin n // x ∉ S}) → ιSite) → ℂ :=
    fun p => encodedBellVec V (p.1, e.symm (p.2.1, p.2.2))
  let ρS : Matrix ((i : {x : Fin n // x ∈ S}) → ιSite) ((i : {x : Fin n // x ∈ S}) → ιSite) ℂ :=
    Matrix.of fun a a' => ∑ r : ιLog, ∑ b : (i : {x : Fin n // x ∉ S}) → ιSite,
      ψ (r, a, b) * star (ψ (r, a', b))
  Matrix.of (fun (p q : ιLog × ((i : {x : Fin n // x ∈ S}) → ιSite)) =>
      ∑ b : (i : {x : Fin n // x ∉ S}) → ιSite, ψ (p.1, p.2, b) * star (ψ (q.1, q.2, b))) =
    (Density.uniform ιLog).val ⊗ₖ ρS

/-- **Operational Quantum Singleton Bound from No-Cloning.**
Any `n`-site isometric quantum encoder `V` with `2 ≤ |ιLog|` that achieves exact
reference decoupling on every subset `S` of size `|S| ≤ d - 1` (`1 ≤ d`) must
satisfy the Quantum Singleton bound `2 * d - 1 ≤ n`. -/
theorem quantum_singleton_from_no_cloning {n d : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (hLog : 2 ≤ Fintype.card ιLog) (hd : 1 ≤ d)
    (V : Matrix (Fin n → ιSite) ιLog ℂ) (hV : Vᴴ * V = 1)
    (hdec : ∀ S : Finset (Fin n), S.card ≤ d - 1 → DecoupledOnSites V S) :
    2 * d - 1 ≤ n := by
  by_contra hlt
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < d - 1
  have hScard : S.card ≤ d - 1 := by
    have hsub : S.image Fin.val ⊆ Finset.range (d - 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hinj : Set.InjOn Fin.val (S : Set (Fin n)) := fun a _ b _ h => Fin.ext h
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (d - 1)).card := Finset.card_le_card hsub
      _ = d - 1 := Finset.card_range (d - 1)
  have hS_eq : S.card = min n (d - 1) := by
    have himg : S.image Fin.val = Finset.range (min n (d - 1)) := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
      · rintro ⟨hkn, hkd⟩; exact ⟨⟨k, hkn⟩, hkd, rfl⟩
    have hinj : Set.InjOn Fin.val (S : Set (Fin n)) := fun a _ b _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  have hSc_card : Sᶜ.card ≤ d - 1 := by
    have hsum : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hdecS : DecoupledOnSites V S := hdec S hScard
  have hdecSc : DecoupledOnSites V Sᶜ := hdec Sᶜ hSc_card
  let e := splitSiteEquiv (ιSite := ιSite) S
  let ψ : ιLog × ((i : {x : Fin n // x ∈ S}) → ιSite) × ((i : {x : Fin n // x ∉ S}) → ιSite) → ℂ :=
    fun p => encodedBellVec V (p.1, e.symm (p.2.1, p.2.2))
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    rw [← encodedBellVec_norm V hV]
    simp only [dotProduct, Pi.star_apply, ψ]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Fintype.sum_equiv e.symm
      (fun p => star (encodedBellVec V (r, e.symm p)) * encodedBellVec V (r, e.symm p))
      (fun x => star (encodedBellVec V (r, x)) * encodedBellVec V (r, x))
      fun _ => rfl
  -- Transfer `DecoupledOnSites V Sᶜ` across `{x // x ∈ Sᶜ} ≃ {x // x ∉ S}`
  let e1 : {x : Fin n // x ∈ Sᶜ} ≃ {x : Fin n // x ∉ S} :=
    { toFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_compl.mpr i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : {x : Fin n // x ∉ Sᶜ} ≃ {x : Fin n // x ∈ S} :=
    { toFun := fun i => ⟨i.1, by have h := i.2; rw [Finset.mem_compl, not_not] at h; exact h⟩
      invFun := fun i => ⟨i.1, by rw [Finset.mem_compl, not_not]; exact i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let fB : ((i : {x : Fin n // x ∈ Sᶜ}) → ιSite) ≃ ((i : {x : Fin n // x ∉ S}) → ιSite) :=
    Equiv.piCongrLeft' (fun _ => ιSite) e1
  let fA : ((i : {x : Fin n // x ∉ Sᶜ}) → ιSite) ≃ ((i : {x : Fin n // x ∈ S}) → ιSite) :=
    Equiv.piCongrLeft' (fun _ => ιSite) e2
  have hsymm_match : ∀ (a : (i : {x : Fin n // x ∈ S}) → ιSite)
      (b : (i : {x : Fin n // x ∉ S}) → ιSite),
      (splitSiteEquiv (ιSite := ιSite) Sᶜ).symm (fB.symm b, fA.symm a) = e.symm (a, b) := by
    intro a b
    funext i
    simp only [splitSiteEquiv, e, fA, fB, Equiv.coe_fn_symm_mk, Equiv.piCongrLeft'_symm_apply]
    by_cases hi : i ∈ S
    · have hic : i ∉ Sᶜ := by simpa using hi
      simp [hi, hic, e2]
    · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      simp [hi, hic, e1]
  have hdecB : Matrix.of (fun (p q : ιLog × ((i : {x : Fin n // x ∉ S}) → ιSite)) =>
        ∑ a : (i : {x : Fin n // x ∈ S}) → ιSite, ψ (p.1, a, p.2) * star (ψ (q.1, a, q.2))) =
      (Density.uniform ιLog).val ⊗ₖ
        Matrix.of (fun b b' => ∑ r : ιLog, ∑ a : (i : {x : Fin n // x ∈ S}) → ιSite,
          ψ (r, a, b) * star (ψ (r, a, b'))) := by
    ext ⟨r, b⟩ ⟨r', b'⟩
    have hpt := congrFun (congrFun hdecSc (r, fB.symm b)) (r', fB.symm b')
    simp only [Matrix.of_apply, Matrix.kronecker_apply] at hpt ⊢
    have hL : ∑ a : (i : {x : Fin n // x ∉ Sᶜ}) → ιSite,
        encodedBellVec V (r, (splitSiteEquiv Sᶜ).symm (fB.symm b, a)) *
          star (encodedBellVec V (r', (splitSiteEquiv Sᶜ).symm (fB.symm b', a))) =
        ∑ a : (i : {x : Fin n // x ∈ S}) → ιSite, ψ (r, a, b) * star (ψ (r', a, b')) := by
      refine Fintype.sum_equiv fA _ _ fun a => ?_
      have h1 : (splitSiteEquiv Sᶜ).symm (fB.symm b, a) = e.symm (fA a, b) := by
        simpa using hsymm_match (fA a) b
      have h2 : (splitSiteEquiv Sᶜ).symm (fB.symm b', a) = e.symm (fA a, b') := by
        simpa using hsymm_match (fA a) b'
      simp only [ψ, h1, h2]
    have hR : ∑ r₀ : ιLog, ∑ a : (i : {x : Fin n // x ∉ Sᶜ}) → ιSite,
        encodedBellVec V (r₀, (splitSiteEquiv Sᶜ).symm (fB.symm b, a)) *
          star (encodedBellVec V (r₀, (splitSiteEquiv Sᶜ).symm (fB.symm b', a))) =
        ∑ r₀ : ιLog, ∑ a : (i : {x : Fin n // x ∈ S}) → ιSite,
          ψ (r₀, a, b) * star (ψ (r₀, a, b')) := by
      refine Finset.sum_congr rfl fun r₀ _ => Fintype.sum_equiv fA _ _ fun a => ?_
      have h1 : (splitSiteEquiv Sᶜ).symm (fB.symm b, a) = e.symm (fA a, b) := by
        simpa using hsymm_match (fA a) b
      have h2 : (splitSiteEquiv Sᶜ).symm (fB.symm b', a) = e.symm (fA a, b') := by
        simpa using hsymm_match (fA a) b'
      simp only [ψ, h1, h2]
    rw [hL, hR] at hpt
    exact hpt
  exact no_complementary_decoupling hLog ψ hnorm _ _ hdecS hdecB rfl rfl

/-- **Operational Stretched-Horizon Gap Theorem.**
Chaining `quantum_singleton_from_no_cloning` directly into `QuantumGap.lean`:
any `n`-site isometric quantum encoder with `2 ≤ |ιLog|` and exact `(d - 1)`-site
reference decoupling (`2 ≤ d`) is forced by no-cloning alone to satisfy
`2 * d - 1 ≤ n` and a strictly positive unknown-skew ambiguity gap
`unknownGapWidth n d ≥ d - 1 ≥ 2 * unknownRadius d` (zero assumed coding bounds). -/
theorem operational_quantum_singleton_forces_gap {n d : ℕ} {ιLog ιSite : Type}
    [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog] [Fintype ιSite]
    (hLog : 2 ≤ Fintype.card ιLog) (hd : 2 ≤ d)
    (V : Matrix (Fin n → ιSite) ιLog ℂ) (hV : Vᴴ * V = 1)
    (hdec : ∀ S : Finset (Fin n), S.card ≤ d - 1 → DecoupledOnSites V S) :
    2 * d - 1 ≤ n ∧
    d - 1 ≤ unknownGapWidth n d ∧
    2 * unknownRadius d ≤ unknownGapWidth n d ∧
    0 < unknownGapWidth n d := by
  have hsing : 2 * d - 1 ≤ n :=
    quantum_singleton_from_no_cloning hLog (by omega) V hV hdec
  obtain ⟨h1, h2⟩ := quantum_singleton_forces_gap n d (by omega) hsing
  exact ⟨hsing, h1, h2, by omega⟩

end NoCloning

/-! ### Section 2: Commuting-Clock vs. Holographic Separation (`rep3V` Sharp Cliff) -/

section Rep3Separation

/-- Single-qubit Pauli `X` on `Bool`. -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- Single-qubit Pauli `Y` on `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then (if b then -Complex.I else Complex.I) else 0

/-- Single-qubit Pauli `Z` on `Bool`. -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then -1 else 1) else 0

/-- `n`-qubit tensor product `⨂_{i : Fin n} M i` on `Fin n → Bool`. -/
def tensorN {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, M i (x i) (y i)

theorem tensorN_one {n : ℕ} :
    tensorN (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

theorem tensorN_conjTranspose {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    (tensorN M)ᴴ = tensorN (fun i => (M i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorN, Matrix.of_apply, star_prod]

theorem tensorN_mul {n : ℕ} (M N : Fin n → Matrix Bool Bool ℂ) :
    tensorN M * tensorN N = tensorN (fun i => M i * N i) := by
  ext x z
  simp only [Matrix.mul_apply, tensorN, Matrix.of_apply]
  have hprod : (∏ i : Fin n, ∑ b : Bool, M i (x i) b * N i b (z i)) =
      ∑ y : Fin n → Bool, ∏ i : Fin n, (M i (x i) (y i) * N i (y i) (z i)) :=
    Fintype.prod_sum fun i b => M i (x i) b * N i b (z i)
  rw [hprod]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Transversal clock tick on `n` qubits: `I` on frozen sites, `U` on active sites. -/
def qubitTick {n : ℕ} (U : Matrix Bool Bool ℂ) (frozen : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorN fun i => if i ∈ frozen then 1 else U

/-- 3-qubit bit-flip encoder `|0⟩ ↦ |000⟩`, `|1⟩ ↦ |111⟩` on `Fin 3 → Bool`. -/
def rep3V : Matrix (Fin 3 → Bool) Bool ℂ :=
  Matrix.of fun x b => if x = fun _ => b then 1 else 0

theorem rep3V_isometry : rep3Vᴴ * rep3V = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, rep3V, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 3 => a)]
  · by_cases h : a = b
    · subst h; simp
    · have hne : (fun _ : Fin 3 => a) ≠ (fun _ : Fin 3 => b) :=
        fun heq => h (congrFun heq 0)
      simp [h, hne]
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The 4 bit-flip syndrome error operators `{I, X₀, X₁, X₂}` for `rep3V`. -/
def rep3Error : Fin 4 → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => tensorN fun i => if i = 0 then pauliX else 1
  | ⟨2, _⟩ => tensorN fun i => if i = 1 then pauliX else 1
  | ⟨3, _⟩ => tensorN fun i => if i = 2 then pauliX else 1

/-- Syndrome recovery Kraus operators `K_α = P_code * E_αᴴ` for `rep3V`. -/
def rep3Kraus (α : Fin 4) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  (rep3V * rep3Vᴴ) * (rep3Error α)ᴴ

/-- 3-qubit bit-flip syndrome recovery channel `R(X) = ∑_{α : Fin 4} K_α X K_αᴴ`. -/
def rep3Recovery : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ →ₗ[ℂ]
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  ∑ α : Fin 4, conjMap (rep3Kraus α)

private theorem rep3_pauliX_herm : pauliXᴴ = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

private theorem rep3_pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pauliX]

private theorem rep3_proj_mul_self :
    (rep3V * rep3Vᴴ) * (rep3V * rep3Vᴴ) = rep3V * rep3Vᴴ := by
  calc (rep3V * rep3Vᴴ) * (rep3V * rep3Vᴴ)
      = rep3V * (rep3Vᴴ * rep3V) * rep3Vᴴ := by simp [Matrix.mul_assoc]
    _ = rep3V * rep3Vᴴ := by rw [rep3V_isometry, Matrix.mul_one]

private def rep3Flip (α : Fin 4) (u : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i => if α.1 = i.1 + 1 then !u i else u i

private theorem rep3Flip_inv (α : Fin 4) (u : Fin 3 → Bool) :
    rep3Flip α (rep3Flip α u) = u := by
  funext i; unfold rep3Flip; split_ifs <;> simp

private theorem rep3_error_apply (α : Fin 4) (x y : Fin 3 → Bool) :
    rep3Error α x y = if x = rep3Flip α y then 1 else 0 := by
  have hx : x = rep3Flip α y ↔
      (x 0 = rep3Flip α y 0 ∧ x 1 = rep3Flip α y 1 ∧ x 2 = rep3Flip α y 2) :=
    ⟨fun h => ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
     fun ⟨h0, h1, h2⟩ => by funext i; fin_cases i <;> assumption⟩
  simp only [hx]
  fin_cases α
  · simp only [rep3Error, Matrix.one_apply, rep3Flip]
    have hx' : x = y ↔ (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) :=
      ⟨fun h => ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
       fun ⟨h0, h1, h2⟩ => by funext i; fin_cases i <;> assumption⟩
    simp only [hx']; simp
  · simp only [rep3Error, tensorN, Matrix.of_apply, Fin.prod_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
      simp [pauliX, rep3Flip, hy0, hy1, hy2]
  · simp only [rep3Error, tensorN, Matrix.of_apply, Fin.prod_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
      simp [pauliX, rep3Flip, hy0, hy1, hy2]
  · simp only [rep3Error, tensorN, Matrix.of_apply, Fin.prod_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
      simp [pauliX, rep3Flip, hy0, hy1, hy2]

private theorem rep3Error_herm (α : Fin 4) : (rep3Error α)ᴴ = rep3Error α := by
  fin_cases α
  · simp [rep3Error]
  · simp [rep3Error, tensorN_conjTranspose, rep3_pauliX_herm, apply_ite]
  · simp [rep3Error, tensorN_conjTranspose, rep3_pauliX_herm, apply_ite]
  · simp [rep3Error, tensorN_conjTranspose, rep3_pauliX_herm, apply_ite]

private def rep3BasisEquiv : Fin 4 × Bool ≃ (Fin 3 → Bool) where
  toFun p := rep3Flip p.1 (fun _ => p.2)
  invFun x :=
    let b0 : Bool := (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)
    (if x 0 ≠ b0 then 1 else if x 1 ≠ b0 then 2 else if x 2 ≠ b0 then 3 else 0, b0)
  left_inv p := by
    rcases p with ⟨α, b⟩
    fin_cases α <;> cases b <;> decide
  right_inv x := by
    funext i
    fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [rep3Flip, h0, h1, h2]

private theorem rep3_error_mul_V (α : Fin 4) (x : Fin 3 → Bool) (b : Bool) :
    (rep3Error α * rep3V) x b = if x = rep3BasisEquiv (α, b) then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [rep3_error_apply, rep3V, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 3 => b)]
  · simp [rep3BasisEquiv]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem rep3_kraus_complete :
    ∑ α : Fin 4, (rep3Kraus α)ᴴ * rep3Kraus α = 1 := by
  have hterm : ∀ α : Fin 4, (rep3Kraus α)ᴴ * rep3Kraus α =
      (rep3Error α * rep3V) * (rep3Error α * rep3V)ᴴ := by
    intro α
    unfold rep3Kraus
    calc ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)ᴴ * ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)
        = rep3Error α * ((rep3V * rep3Vᴴ) * (rep3V * rep3Vᴴ)) * (rep3Error α)ᴴ := by
            simp [Matrix.mul_assoc]
      _ = (rep3Error α * rep3V) * (rep3Error α * rep3V)ᴴ := by
            rw [rep3_proj_mul_self]; simp [Matrix.mul_assoc]
  simp only [hterm]
  ext x y
  have hentry : ∀ α : Fin 4, ((rep3Error α * rep3V) * (rep3Error α * rep3V)ᴴ) x y =
      ∑ b : Bool, (if x = rep3BasisEquiv (α, b) then (1 : ℂ) else 0) *
        (if y = rep3BasisEquiv (α, b) then (1 : ℂ) else 0) := by
    intro α
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_apply, rep3_error_mul_V, rep3_error_mul_V]
    by_cases hy : y = rep3BasisEquiv (α, b) <;> simp [hy]
  simp only [Matrix.sum_apply, hentry, Matrix.one_apply]
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single (rep3BasisEquiv.symm x)]
  · rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, one_mul]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro p _ hp
    have hne : x ≠ rep3BasisEquiv p := fun h => hp (rep3BasisEquiv.injective (by simp [h]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isChannel_rep3Recovery : IsChannel rep3Recovery where
  cp := isCompletelyPositive_of_kraus rep3Kraus rep3Recovery (fun X => by simp [rep3Recovery, conjMap])
  tp X := by
    change (∑ α : Fin 4, conjMap (rep3Kraus α) X).trace = X.trace
    rw [Matrix.trace_sum]
    have htr : ∑ α : Fin 4, (conjMap (rep3Kraus α) X).trace =
        ((∑ α : Fin 4, (rep3Kraus α)ᴴ * rep3Kraus α) * X).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ => trace_conjMap (rep3Kraus α) X
    rw [htr, rep3_kraus_complete, Matrix.one_mul]

theorem rep3Recovery_lands_in_code (X : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :
    (rep3V * rep3Vᴴ) * rep3Recovery X * (rep3V * rep3Vᴴ) = rep3Recovery X := by
  change (rep3V * rep3Vᴴ) * (∑ α : Fin 4, rep3Kraus α * X * (rep3Kraus α)ᴴ) *
      (rep3V * rep3Vᴴ) = ∑ α : Fin 4, rep3Kraus α * X * (rep3Kraus α)ᴴ
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold rep3Kraus
  calc (rep3V * rep3Vᴴ) * (((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ) * X *
          ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)ᴴ) * (rep3V * rep3Vᴴ)
      = ((rep3V * rep3Vᴴ) * (rep3V * rep3Vᴴ)) * (rep3Error α)ᴴ * X * rep3Error α *
          ((rep3V * rep3Vᴴ) * (rep3V * rep3Vᴴ)) := by
            simp [Matrix.mul_assoc]
    _ = (rep3V * rep3Vᴴ) * (rep3Error α)ᴴ * X * ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)ᴴ := by
            rw [rep3_proj_mul_self]; simp [Matrix.mul_assoc]

private theorem rep3_induced_kraus (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :
    inducedLogicalChannel rep3V rep3Recovery (conjMap U) =
      ∑ α : Fin 4, conjMap (rep3Vᴴ * (rep3Error α)ᴴ * U * rep3V) := by
  ext X a b
  have hmat :
      rep3Vᴴ * (∑ α : Fin 4, rep3Kraus α * (U * (rep3V * X * rep3Vᴴ) * Uᴴ) * (rep3Kraus α)ᴴ) *
        rep3Vᴴᴴ =
      ∑ α : Fin 4, (rep3Vᴴ * (rep3Error α)ᴴ * U * rep3V) * X *
        (rep3Vᴴ * (rep3Error α)ᴴ * U * rep3V)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : rep3Vᴴ * rep3Kraus α = rep3Vᴴ * (rep3Error α)ᴴ := by
      unfold rep3Kraus
      calc rep3Vᴴ * ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)
          = (rep3Vᴴ * rep3V) * rep3Vᴴ * (rep3Error α)ᴴ := by simp [Matrix.mul_assoc]
        _ = rep3Vᴴ * (rep3Error α)ᴴ := by rw [rep3V_isometry, Matrix.one_mul]
    have h2 : (rep3Kraus α)ᴴ * rep3V = rep3Error α * rep3V := by
      unfold rep3Kraus
      calc ((rep3V * rep3Vᴴ) * (rep3Error α)ᴴ)ᴴ * rep3V
          = rep3Error α * rep3V * (rep3Vᴴ * rep3V) := by simp [Matrix.mul_assoc]
        _ = rep3Error α * rep3V := by rw [rep3V_isometry, Matrix.mul_one]
    rw [Matrix.conjTranspose_conjTranspose]
    calc rep3Vᴴ * (rep3Kraus α * (U * (rep3V * X * rep3Vᴴ) * Uᴴ) * (rep3Kraus α)ᴴ) * rep3V
        = (rep3Vᴴ * rep3Kraus α) * U * rep3V * X * rep3Vᴴ * Uᴴ * ((rep3Kraus α)ᴴ * rep3V) := by
            simp [Matrix.mul_assoc]
      _ = (rep3Vᴴ * (rep3Error α)ᴴ * U * rep3V) * X * (rep3Vᴴ * (rep3Error α)ᴴ * U * rep3V)ᴴ := by
            rw [h1, h2]; simp [Matrix.mul_assoc]
  exact congrFun (congrFun hmat a) b

private theorem rep3_logical_kraus_eval (frozen : Finset (Fin 3)) (α : Fin 4) :
    rep3Vᴴ * (rep3Error α)ᴴ * qubitTick pauliX frozen * rep3V =
      if (∀ i : Fin 3, (i ∈ frozen) = (α.1 = i.1 + 1)) then pauliX
      else if (∀ i : Fin 3, (i ∉ frozen) = (α.1 = i.1 + 1)) then 1
      else 0 := by
  rw [rep3Error_herm]
  ext a b
  have hL : (rep3Vᴴ * rep3Error α * qubitTick pauliX frozen * rep3V) a b =
      (rep3Error α * qubitTick pauliX frozen) (fun _ => a) (fun _ => b) := by
    have hassoc : rep3Vᴴ * rep3Error α * qubitTick pauliX frozen * rep3V =
        rep3Vᴴ * ((rep3Error α * qubitTick pauliX frozen) * rep3V) := by simp [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, rep3V, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 3 => a)]
    · simp only [↓reduceIte, star_one, one_mul, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 3 => b)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL]
  have hmul : (rep3Error α * qubitTick pauliX frozen) (fun _ => a) (fun _ => b) =
      qubitTick pauliX frozen (rep3Flip α (fun _ => a)) (fun _ => b) := by
    rw [Matrix.mul_apply]
    simp only [rep3_error_apply]
    rw [Finset.sum_eq_single (rep3Flip α (fun _ => a))]
    · simp [rep3Flip_inv]
    · intro x _ hx
      have hne : (fun _ : Fin 3 => a) ≠ rep3Flip α x := fun heq =>
        hx (by rw [heq, rep3Flip_inv])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul]
  have h1 : ∀ u v : Bool, (1 : Matrix Bool Bool ℂ) u v = if u = v then 1 else 0 := fun _ _ =>
    Matrix.one_apply
  simp only [qubitTick, tensorN, Matrix.of_apply, Fin.prod_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ frozen <;> by_cases h1f : (1 : Fin 3) ∈ frozen <;>
    by_cases h2 : (2 : Fin 3) ∈ frozen <;> fin_cases α <;> cases a <;> cases b <;>
    simp [h0, h1f, h2, rep3Flip, pauliX, h1, Fin.forall_fin_succ]

/-- **Commuting-Clock Sharp-Cliff Theorem (3-Qubit Bit-Flip Code).**
Quantum superposition alone does *not* force a stretched horizon: for the
3-qubit bit-flip code `rep3V` under the commuting transversal tick `X ⊗ X ⊗ X`,
every quantum state experiences a zero-gap sharp cliff across all 8 freeze
patterns (`frozen.card ≤ 1` → exact `conjMap pauliX`; `2 ≤ frozen.card` →
exact `conjMap 1`). -/
theorem rep3_sharp_cliff_all_quantum_states (frozen : Finset (Fin 3)) :
    (frozen.card ≤ 1 →
      inducedLogicalChannel rep3V rep3Recovery (conjMap (qubitTick pauliX frozen)) =
        conjMap pauliX) ∧
    (2 ≤ frozen.card →
      inducedLogicalChannel rep3V rep3Recovery (conjMap (qubitTick pauliX frozen)) =
        conjMap 1) := by
  rw [rep3_induced_kraus]
  simp only [rep3_logical_kraus_eval]
  have hcard : frozen.card = (if (0 : Fin 3) ∈ frozen then 1 else 0) +
      (if (1 : Fin 3) ∈ frozen then 1 else 0) + (if (2 : Fin 3) ∈ frozen then 1 else 0) := by
    have : frozen = Finset.univ.filter fun i : Fin 3 => i ∈ frozen := by ext i; simp
    conv_lhs => rw [this]
    rw [Finset.card_filter, Fin.sum_univ_three]
  constructor <;> intro hsz <;>
    (by_cases h0 : (0 : Fin 3) ∈ frozen <;> by_cases h1 : (1 : Fin 3) ∈ frozen <;>
      by_cases h2 : (2 : Fin 3) ∈ frozen)
  all_goals
    simp only [h0, h1, h2, ↓reduceIte] at hcard
    first
    | omega
    | (ext X a b; simp [Fin.sum_univ_four, Fin.forall_fin_succ, h0, h1, h2, conjMap])

/-- **Why `rep3V` Bypasses No-Cloning.**
Single-site `Z₀` is already logical `Z` (`(Z ⊗ I ⊗ I) * rep3V = rep3V * Z`),
and site `0` fails exact reference decoupling (`¬ DecoupledOnSites rep3V {0}`),
so `rep3V` is a classical bit-flip code (`d_Z = 1`), not a quantum erasure code. -/
theorem rep3_not_decoupled_site0 :
    (tensorN (fun i : Fin 3 => if i = 0 then pauliZ else 1)) * rep3V = rep3V * pauliZ ∧
    ¬ DecoupledOnSites rep3V ({0} : Finset (Fin 3)) := by
  constructor
  · ext x b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [rep3V, Matrix.of_apply, tensorN, Fin.prod_univ_three, pauliZ]
    rw [Finset.sum_eq_single (fun _ : Fin 3 => b)]
    · rw [Finset.sum_eq_single b]
      · by_cases hx : x = fun _ => b
        · subst hx; cases b <;> simp
        · have hex : x 0 ≠ b ∨ x 1 ≠ b ∨ x 2 ≠ b := by
            by_contra hall; push Not at hall
            exact hx (by funext i; fin_cases i <;> tauto)
          rcases hex with h | h | h <;> cases b <;> simp [hx, h]
      · intro c _ hcb; simp [hcb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro hdec
    let e := splitSiteEquiv (ιSite := Bool) ({0} : Finset (Fin 3))
    let fT : (i : {x : Fin 3 // x ∈ ({0} : Finset (Fin 3))}) → Bool := fun _ => true
    have hpt := congrFun (congrFun hdec (false, fT)) (false, fT)
    simp only [Matrix.of_apply, Matrix.kronecker_apply, Density.uniform_val, Matrix.smul_apply,
      Matrix.one_apply_eq, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul, mul_one] at hpt
    have hL0 : ∑ b : (i : {x : Fin 3 // x ∉ ({0} : Finset (Fin 3))}) → Bool,
        encodedBellVec rep3V (false, e.symm (fT, b)) *
          star (encodedBellVec rep3V (false, e.symm (fT, b))) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [encodedBellVec_apply]
      have hne : e.symm (fT, b) ≠ fun _ => false := by
        intro heq
        have h0 := congrFun heq 0
        simp [e, splitSiteEquiv, fT] at h0
      simp [rep3V, hne]
    have hR : ∑ r : Bool, ∑ b : (i : {x : Fin 3 // x ∉ ({0} : Finset (Fin 3))}) → Bool,
        encodedBellVec rep3V (r, e.symm (fT, b)) *
          star (encodedBellVec rep3V (r, e.symm (fT, b))) = (2 : ℂ)⁻¹ := by
      rw [Fintype.sum_bool, hL0, add_zero]
      let bT : (i : {x : Fin 3 // x ∉ ({0} : Finset (Fin 3))}) → Bool := fun _ => true
      rw [Finset.sum_eq_single bT]
      · have heq : e.symm (fT, bT) = fun _ => true := by
          funext i; by_cases hi : i ∈ ({0} : Finset (Fin 3)) <;> simp [e, splitSiteEquiv, fT, bT]
        rw [encodedBellVec_apply, heq]
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        simp only [rep3V, Matrix.of_apply, ↓reduceIte, mul_one, star_inv₀, Complex.star_def,
          Complex.conj_ofReal, Fintype.card_bool, Nat.cast_ofNat]
        rw [← mul_inv, hsq]
      · intro b _ hb
        rw [encodedBellVec_apply]
        have hne : e.symm (fT, b) ≠ fun _ => true := by
          intro heq
          apply hb
          funext ⟨i, hi⟩
          have hi0 : i ≠ 0 := by simpa using hi
          have h := congrFun heq i
          simpa [e, splitSiteEquiv, hi0, bT] using h
        simp [rep3V, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL0, hR] at hpt
    norm_num at hpt

end Rep3Separation

/-! ### Section 3: Exact `[[5,1,3]]` HaPPY Code & Unconditional Stretched-Horizon Channels -/

section Happy513

/-! #### Computable Gaussian integers and 5-bit indexing -/

/-- Gaussian-integer addition `(a₁ + a₂ i) + (b₁ + b₂ i)`. -/
def giAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

/-- Gaussian-integer multiplication `(a₁ + a₂ i)(b₁ + b₂ i)`. -/
def giMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Embed `ℤ × ℤ` into `ℂ` as `a.1 + a.2 * i`. -/
def giToC (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

private theorem giToC_add (a b : ℤ × ℤ) : giToC (giAdd a b) = giToC a + giToC b := by
  simp only [giToC, giAdd, Int.cast_add]; ring

private theorem giToC_mul (a b : ℤ × ℤ) : giToC (giMul a b) = giToC a * giToC b := by
  simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  calc ((a.1 : ℂ) * b.1 - a.2 * b.2) + ((a.1 : ℂ) * b.2 + a.2 * b.1) * Complex.I
      = (a.1 : ℂ) * b.1 + (a.1 : ℂ) * b.2 * Complex.I + a.2 * b.1 * Complex.I +
          a.2 * b.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = ((a.1 : ℂ) + a.2 * Complex.I) * ((b.1 : ℂ) + b.2 * Complex.I) := by ring

def giSumFin {m : ℕ} (f : Fin m → ℤ × ℤ) : ℤ × ℤ :=
  Fin.foldl m (fun acc i => giAdd acc (f i)) (0, 0)

private theorem giToC_giSumFin {m : ℕ} (f : Fin m → ℤ × ℤ) :
    giToC (giSumFin f) = ∑ i : Fin m, giToC (f i) := by
  induction m with
  | zero => simp [giSumFin, giToC]
  | succ m ih =>
    unfold giSumFin
    rw [Fin.foldl_succ_last, giToC_add, Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin m => f i.castSucc)
    unfold giSumFin at hprev
    rw [hprev]

/-- Bijection `Fin 32 ≃ (Fin 5 → Bool)` via 5-bit binary expansion. -/
def bit5Equiv : Fin 32 ≃ (Fin 5 → Bool) where
  toFun k i := (k.1 >>> (4 - i.1)) % 2 = 1
  invFun x :=
    ⟨(if x 0 then 16 else 0) + (if x 1 then 8 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 2 else 0) + (if x 4 then 1 else 0), by
      split_ifs <;> omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv x := by
    funext i
    fin_cases i <;>
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      cases h3 : x 3 <;> cases h4 : x 4 <;> simp [h0, h1, h2, h3, h4]

/-! #### Single-qubit and 5-qubit Pauli algebra -/

/-- Single-qubit Pauli matrices indexed by `Fin 4` (`0 ↦ I, 1 ↦ X, 2 ↦ Y, 3 ↦ Z`). -/
def pauliMat : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliX
  | ⟨2, _⟩ => pauliY
  | ⟨3, _⟩ => pauliZ

/-- Bit flip action of Pauli `p : Fin 4` on `Bool`. -/
def pauliFlip (p : Fin 4) (b : Bool) : Bool :=
  if p.1 = 1 ∨ p.1 = 2 then !b else b

/-- Gaussian-integer phase factor of `pauliMat p (pauliFlip p b) b`. -/
def pauliPhaseGI (p : Fin 4) (b : Bool) : ℤ × ℤ :=
  match p.1 with
  | 0 => (1, 0)
  | 1 => (1, 0)
  | 2 => if b then (0, -1) else (0, 1)
  | _ => if b then (-1, 0) else (1, 0)

private theorem pauliMat_apply (p : Fin 4) (a b : Bool) :
    pauliMat p a b = if a = pauliFlip p b then giToC (pauliPhaseGI p b) else 0 := by
  fin_cases p <;> cases a <;> cases b <;>
    simp [pauliMat, pauliX, pauliY, pauliZ, pauliFlip, pauliPhaseGI, giToC]

private theorem pauliMat_herm (p : Fin 4) : (pauliMat p)ᴴ = pauliMat p := by
  fin_cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [pauliMat, pauliX, pauliY, pauliZ]

/-- Single-qubit Pauli multiplication table: `pauliMat r * pauliMat s = c • pauliMat t`. -/
def pauliMul1 (r s : Fin 4) : (ℤ × ℤ) × Fin 4 :=
  match r.1, s.1 with
  | 0, _ => ((1, 0), s)
  | _, 0 => ((1, 0), r)
  | 1, 1 => ((1, 0), 0)
  | 2, 2 => ((1, 0), 0)
  | 3, 3 => ((1, 0), 0)
  | 1, 2 => ((0, 1), 3)
  | 2, 1 => ((0, -1), 3)
  | 2, 3 => ((0, 1), 1)
  | 3, 2 => ((0, -1), 1)
  | 3, 1 => ((0, 1), 2)
  | _, _ => ((0, -1), 2)

private theorem pauliMat_mul (r s : Fin 4) :
    pauliMat r * pauliMat s = giToC (pauliMul1 r s).1 • pauliMat (pauliMul1 r s).2 := by
  fin_cases r <;> fin_cases s <;> ext a b <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliMat, pauliX, pauliY, pauliZ, pauliMul1, giToC]

/-- 5-qubit Pauli string operator `⨂_{i : Fin 5} pauliMat (p i)`. -/
def pauli5 (p : Fin 5 → Fin 4) : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  tensorN fun i => pauliMat (p i)

/-- Bit flip action of 5-qubit Pauli string `p`. -/
def pauli5Flip (p : Fin 5 → Fin 4) (y : Fin 5 → Bool) : Fin 5 → Bool :=
  fun i => pauliFlip (p i) (y i)

/-- Gaussian-integer phase of `pauli5 p (pauli5Flip p y) y`. -/
def pauli5PhaseGI (p : Fin 5 → Fin 4) (y : Fin 5 → Bool) : ℤ × ℤ :=
  giMul (pauliPhaseGI (p 0) (y 0))
    (giMul (pauliPhaseGI (p 1) (y 1))
      (giMul (pauliPhaseGI (p 2) (y 2))
        (giMul (pauliPhaseGI (p 3) (y 3)) (pauliPhaseGI (p 4) (y 4)))))

private theorem pauli5_apply (p : Fin 5 → Fin 4) (x y : Fin 5 → Bool) :
    pauli5 p x y = if x = pauli5Flip p y then giToC (pauli5PhaseGI p y) else 0 := by
  simp only [pauli5, tensorN, Matrix.of_apply, pauliMat_apply]
  by_cases h : x = pauli5Flip p y
  · subst h
    simp only [↓reduceIte, pauli5Flip, Fin.prod_univ_five, pauli5PhaseGI, giToC_mul]
    ring
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin 5, x i ≠ pauliFlip (p i) (y i) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private theorem pauli5_herm (p : Fin 5 → Fin 4) : (pauli5 p)ᴴ = pauli5 p := by
  unfold pauli5
  rw [tensorN_conjTranspose]
  congr 1; funext i; exact pauliMat_herm (p i)

/-- 5-qubit Pauli product phase and resulting Pauli string. -/
def pauli5MulPhase (p q : Fin 5 → Fin 4) : ℤ × ℤ :=
  giMul (pauliMul1 (p 0) (q 0)).1
    (giMul (pauliMul1 (p 1) (q 1)).1
      (giMul (pauliMul1 (p 2) (q 2)).1
        (giMul (pauliMul1 (p 3) (q 3)).1 (pauliMul1 (p 4) (q 4)).1)))

def pauli5MulOp (p q : Fin 5 → Fin 4) : Fin 5 → Fin 4 :=
  fun i => (pauliMul1 (p i) (q i)).2

private theorem pauli5_mul (p q : Fin 5 → Fin 4) :
    pauli5 p * pauli5 q = giToC (pauli5MulPhase p q) • pauli5 (pauli5MulOp p q) := by
  unfold pauli5
  rw [tensorN_mul]
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_mul,
    pauli5MulPhase, pauli5MulOp, Fin.prod_univ_five, giToC_mul]
  ring

/-! #### Exact `[[5,1,3]]` HaPPY encoder `happyV` -/

/-- Exact sign `(-1)^{adj(x)}` of the 5-cycle graph state on `x : Fin 5 → Bool`. -/
def happySignInt (x : Fin 5 → Bool) : ℤ :=
  let adj : ℕ :=
    (if x 0 && x 1 then 1 else 0) + (if x 1 && x 2 then 1 else 0) +
    (if x 2 && x 3 then 1 else 0) + (if x 3 && x 4 then 1 else 0) +
    (if x 4 && x 0 then 1 else 0)
  if adj % 2 = 0 then 1 else -1

/-- Unnormalized integer entries `4 * happyV x b ∈ {0, 1, -1}` of the `[[5,1,3]]` HaPPY encoder. -/
def happyVInt (x : Fin 5 → Bool) (b : Bool) : ℤ :=
  let wt : ℕ :=
    (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) +
    (if x 3 then 1 else 0) + (if x 4 then 1 else 0)
  if !b then
    if wt % 2 = 0 then happySignInt x else 0
  else
    if wt % 2 = 1 then happySignInt (fun i => !x i) else 0

/-- Exact 5-qubit `[[5,1,3]]` HaPPY holographic isometry `V : ℂ² → (ℂ²)⊗⁵`. -/
noncomputable def happyV : Matrix (Fin 5 → Bool) Bool ℂ :=
  Matrix.of fun x b => (1 / 4 : ℂ) * (happyVInt x b : ℂ)

/-- O(1) lookup table for `happyVInt (bit5Equiv k) b` on `Fin 32 × Bool`. -/
def happyVInt32 (k : Fin 32) (b : Bool) : ℤ :=
  if !b then
    match k.1 with
    | 0 | 5 | 9 | 10 | 18 | 20 => 1
    | 3 | 6 | 12 | 15 | 17 | 23 | 24 | 27 | 29 | 30 => -1
    | _ => 0
  else
    match k.1 with
    | 11 | 13 | 21 | 22 | 26 | 31 => 1
    | 1 | 2 | 4 | 7 | 8 | 14 | 16 | 19 | 25 | 28 => -1
    | _ => 0

private theorem happyVInt_bit5Equiv (k : Fin 32) (b : Bool) :
    happyVInt (bit5Equiv k) b = happyVInt32 k b := by
  fin_cases k <;> cases b <;> decide

/-- Bit-level 5-qubit Pauli flip on `Fin 32` (zero closure allocation). -/
def pauli5Flip32 (p0 p1 p2 p3 p4 : Fin 4) (k : Fin 32) : Fin 32 :=
  let b0 := k.1 / 16 % 2
  let b1 := k.1 / 8 % 2
  let b2 := k.1 / 4 % 2
  let b3 := k.1 / 2 % 2
  let b4 := k.1 % 2
  let c0 := if p0.1 = 1 ∨ p0.1 = 2 then 1 - b0 else b0
  let c1 := if p1.1 = 1 ∨ p1.1 = 2 then 1 - b1 else b1
  let c2 := if p2.1 = 1 ∨ p2.1 = 2 then 1 - b2 else b2
  let c3 := if p3.1 = 1 ∨ p3.1 = 2 then 1 - b3 else b3
  let c4 := if p4.1 = 1 ∨ p4.1 = 2 then 1 - b4 else b4
  ⟨16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4, by
    have h0 : c0 ≤ 1 := by dsimp only [c0, b0]; split_ifs <;> omega
    have h1 : c1 ≤ 1 := by dsimp only [c1, b1]; split_ifs <;> omega
    have h2 : c2 ≤ 1 := by dsimp only [c2, b2]; split_ifs <;> omega
    have h3 : c3 ≤ 1 := by dsimp only [c3, b3]; split_ifs <;> omega
    have h4 : c4 ≤ 1 := by dsimp only [c4, b4]; split_ifs <;> omega
    omega⟩

private theorem decide_flip_bit (f : Prop) [Decidable f] (b : ℕ) (hb : b ≤ 1) :
    decide ((if f then 1 - b else b) = 1) = if f then !decide (b = 1) else decide (b = 1) := by
  by_cases hf : f
  · simp only [hf, ↓reduceIte]
    interval_cases b <;> decide
  · simp [hf]

private theorem bit5Equiv_pauli5Flip32 (p : Fin 5 → Fin 4) (k : Fin 32) :
    bit5Equiv (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) = pauli5Flip p (bit5Equiv k) := by
  let b0 := k.1 / 16 % 2
  let b1 := k.1 / 8 % 2
  let b2 := k.1 / 4 % 2
  let b3 := k.1 / 2 % 2
  let b4 := k.1 % 2
  let c0 := if (p 0).1 = 1 ∨ (p 0).1 = 2 then 1 - b0 else b0
  let c1 := if (p 1).1 = 1 ∨ (p 1).1 = 2 then 1 - b1 else b1
  let c2 := if (p 2).1 = 1 ∨ (p 2).1 = 2 then 1 - b2 else b2
  let c3 := if (p 3).1 = 1 ∨ (p 3).1 = 2 then 1 - b3 else b3
  let c4 := if (p 4).1 = 1 ∨ (p 4).1 = 2 then 1 - b4 else b4
  have hc0 : c0 ≤ 1 := by dsimp only [c0, b0]; split_ifs <;> omega
  have hc1 : c1 ≤ 1 := by dsimp only [c1, b1]; split_ifs <;> omega
  have hc2 : c2 ≤ 1 := by dsimp only [c2, b2]; split_ifs <;> omega
  have hc3 : c3 ≤ 1 := by dsimp only [c3, b3]; split_ifs <;> omega
  have hc4 : c4 ≤ 1 := by dsimp only [c4, b4]; split_ifs <;> omega
  have hv : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 =
      16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4 := rfl
  funext i
  fin_cases i
  · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 16 % 2 = c0 := by rw [hv]; omega
    change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 4) % 2 = 1) =
      if (p 0).1 = 1 ∨ (p 0).1 = 2 then !decide ((k.1 >>> 4) % 2 = 1) else decide ((k.1 >>> 4) % 2 = 1)
    have hsh : ∀ n : ℕ, n >>> 4 = n / 16 := fun n => Nat.shiftRight_eq_div_pow n 4
    simp only [hsh, hbit]
    exact decide_flip_bit _ b0 (by dsimp only [b0]; omega)
  · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 8 % 2 = c1 := by rw [hv]; omega
    change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 3) % 2 = 1) =
      if (p 1).1 = 1 ∨ (p 1).1 = 2 then !decide ((k.1 >>> 3) % 2 = 1) else decide ((k.1 >>> 3) % 2 = 1)
    have hsh : ∀ n : ℕ, n >>> 3 = n / 8 := fun n => Nat.shiftRight_eq_div_pow n 3
    simp only [hsh, hbit]
    exact decide_flip_bit _ b1 (by dsimp only [b1]; omega)
  · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 4 % 2 = c2 := by rw [hv]; omega
    change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 2) % 2 = 1) =
      if (p 2).1 = 1 ∨ (p 2).1 = 2 then !decide ((k.1 >>> 2) % 2 = 1) else decide ((k.1 >>> 2) % 2 = 1)
    have hsh : ∀ n : ℕ, n >>> 2 = n / 4 := fun n => Nat.shiftRight_eq_div_pow n 2
    simp only [hsh, hbit]
    exact decide_flip_bit _ b2 (by dsimp only [b2]; omega)
  · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 2 % 2 = c3 := by rw [hv]; omega
    change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 1) % 2 = 1) =
      if (p 3).1 = 1 ∨ (p 3).1 = 2 then !decide ((k.1 >>> 1) % 2 = 1) else decide ((k.1 >>> 1) % 2 = 1)
    have hsh : ∀ n : ℕ, n >>> 1 = n / 2 := fun n => Nat.shiftRight_eq_div_pow n 1
    simp only [hsh, hbit]
    exact decide_flip_bit _ b3 (by dsimp only [b3]; omega)
  · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 % 2 = c4 := by rw [hv]; omega
    change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 0) % 2 = 1) =
      if (p 4).1 = 1 ∨ (p 4).1 = 2 then !decide ((k.1 >>> 0) % 2 = 1) else decide ((k.1 >>> 0) % 2 = 1)
    simp only [Nat.shiftRight_zero, hbit]
    exact decide_flip_bit _ b4 (by dsimp only [b4]; omega)

/-- Single-qubit Pauli anticommutation indicator (`true` iff `r` and `s` anticommute). -/
def pauliAnticomm (r s : Fin 4) : Bool :=
  r.1 != 0 && s.1 != 0 && r.1 != s.1

/-- 5-qubit Pauli anticommutation indicator on explicit coordinates. -/
def pauli5Anticomm5 (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : Fin 4) : Bool :=
  xor (pauliAnticomm p0 q0)
    (xor (pauliAnticomm p1 q1)
      (xor (pauliAnticomm p2 q2)
        (xor (pauliAnticomm p3 q3) (pauliAnticomm p4 q4))))

/-- The 4 cyclic stabilizer generators `X I X Z Z`, `Z X I X Z`, `Z Z X I X`, `X Z Z X I`
of the `[[5,1,3]]` HaPPY code `happyV`. -/
def happyStabIdx (m : Fin 4) : Fin 5 → Fin 4 :=
  match m.1 with
  | 0 => ![1, 0, 1, 3, 3]
  | 1 => ![3, 1, 0, 1, 3]
  | 2 => ![3, 3, 1, 0, 1]
  | _ => ![1, 3, 3, 1, 0]

/-- Fast check whether a 5-qubit Pauli string commutes with all 4 `[[5,1,3]]` stabilizers. -/
def commutesWithHappyStabs5 (p0 p1 p2 p3 p4 : Fin 4) : Bool :=
  !(pauli5Anticomm5 p0 p1 p2 p3 p4 1 0 1 3 3 ||
    pauli5Anticomm5 p0 p1 p2 p3 p4 3 1 0 1 3 ||
    pauli5Anticomm5 p0 p1 p2 p3 p4 3 3 1 0 1 ||
    pauli5Anticomm5 p0 p1 p2 p3 p4 1 3 3 1 0)

private theorem pauliMat_comm (r s : Fin 4) :
    pauliMat r * pauliMat s =
      (if pauliAnticomm r s then (-1 : ℂ) else 1) • (pauliMat s * pauliMat r) := by
  fin_cases r <;> fin_cases s <;> ext a b <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliMat, pauliX, pauliY, pauliZ, pauliAnticomm]

private theorem mul_sign_xor (a b : Bool) :
    (if a = true then (-1 : ℂ) else 1) * (if b = true then (-1 : ℂ) else 1) =
      if xor a b = true then (-1 : ℂ) else 1 := by
  cases a <;> cases b <;> simp

private theorem pauli5_comm (p q : Fin 5 → Fin 4) :
    pauli5 p * pauli5 q =
      (if pauli5Anticomm5 (p 0) (p 1) (p 2) (p 3) (p 4) (q 0) (q 1) (q 2) (q 3) (q 4)
        then (-1 : ℂ) else 1) • (pauli5 q * pauli5 p) := by
  unfold pauli5
  rw [tensorN_mul, tensorN_mul]
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hpt : ∀ i : Fin 5,
      (pauliMat (p i) * pauliMat (q i)) (x i) (y i) =
      (if pauliAnticomm (p i) (q i) = true then (-1 : ℂ) else 1) *
        (pauliMat (q i) * pauliMat (p i)) (x i) (y i) := fun i => by
    rw [pauliMat_comm (p i) (q i)]; simp
  simp_rw [hpt, Finset.prod_mul_distrib]
  congr 1
  simp only [Fin.prod_univ_five, pauli5Anticomm5, mul_sign_xor, Bool.xor_assoc]
  exact if_congr Iff.rfl rfl rfl

private theorem pauli5PhaseGI_bit5Equiv (p : Fin 5 → Fin 4) (k : Fin 32) :
    pauli5PhaseGI p (bit5Equiv k) =
      giMul (pauliPhaseGI (p 0) (k.1 / 16 % 2 = 1))
        (giMul (pauliPhaseGI (p 1) (k.1 / 8 % 2 = 1))
          (giMul (pauliPhaseGI (p 2) (k.1 / 4 % 2 = 1))
            (giMul (pauliPhaseGI (p 3) (k.1 / 2 % 2 = 1))
              (pauliPhaseGI (p 4) (k.1 % 2 = 1))))) := by
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  unfold pauli5PhaseGI bit5Equiv
  simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
    Nat.shiftRight_eq_div_pow]
  norm_num

private theorem pauliFlip_invol (r : Fin 4) (b : Bool) : pauliFlip r (pauliFlip r b) = b := by
  fin_cases r <;> cases b <;> decide

private theorem pauli5Flip_invol (q : Fin 5 → Fin 4) (x : Fin 5 → Bool) :
    pauli5Flip q (pauli5Flip q x) = x := by
  funext i; exact pauliFlip_invol (q i) (x i)

private theorem happyStab_fix (m : Fin 4) :
    pauli5 (happyStabIdx m) * happyV = happyV := by
  let q := happyStabIdx m
  have hchk : ∀ m : Fin 4, ∀ k : Fin 32, ∀ b : Bool,
      let q := happyStabIdx m
      let k' := pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k
      let ph := giMul (pauliPhaseGI (q 0) (k'.1 / 16 % 2 = 1))
        (giMul (pauliPhaseGI (q 1) (k'.1 / 8 % 2 = 1))
          (giMul (pauliPhaseGI (q 2) (k'.1 / 4 % 2 = 1))
            (giMul (pauliPhaseGI (q 3) (k'.1 / 2 % 2 = 1))
              (pauliPhaseGI (q 4) (k'.1 % 2 = 1)))))
      giMul ph (happyVInt32 k' b, 0) = (happyVInt32 k b, 0) := by
    decide
  ext x b
  rw [Matrix.mul_apply]
  have hsingle : ∑ y : Fin 5 → Bool, pauli5 q x y * happyV y b =
      giToC (pauli5PhaseGI q (pauli5Flip q x)) * happyV (pauli5Flip q x) b := by
    rw [Finset.sum_eq_single (pauli5Flip q x)]
    · rw [pauli5_apply, pauli5Flip_invol]; simp
    · intro y _ hy
      rw [pauli5_apply]
      have hne : x ≠ pauli5Flip q y := fun h => hy (by rw [h, pauli5Flip_invol])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsingle]
  let k := bit5Equiv.symm x
  have hkx : x = bit5Equiv k := (Equiv.apply_symm_apply bit5Equiv x).symm
  rw [hkx, ← bit5Equiv_pauli5Flip32, pauli5PhaseGI_bit5Equiv]
  simp only [happyV, Matrix.of_apply, happyVInt_bit5Equiv]
  have hc := congrArg giToC (hchk m k b)
  rw [giToC_mul] at hc
  have h0 : ∀ z : ℤ, giToC (z, 0) = (z : ℂ) := fun z => by simp [giToC]
  rw [h0, h0] at hc
  change giToC _ * ((1 / 4 : ℂ) * (happyVInt32 _ b : ℂ)) = (1 / 4 : ℂ) * (happyVInt32 k b : ℂ)
  rw [← mul_left_comm, hc]

private theorem happyV_pauli5_eq_zero_of_anticomm (p : Fin 5 → Fin 4)
    (h : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4) = false) :
    happyVᴴ * pauli5 p * happyV = 0 := by
  have hex : ∃ m : Fin 4,
      pauli5Anticomm5 (p 0) (p 1) (p 2) (p 3) (p 4)
        (happyStabIdx m 0) (happyStabIdx m 1) (happyStabIdx m 2)
        (happyStabIdx m 3) (happyStabIdx m 4) = true := by
    unfold commutesWithHappyStabs5 at h
    rw [Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h0 | h1) | h2) | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  obtain ⟨m, hm⟩ := hex
  let S := pauli5 (happyStabIdx m)
  have hS : S * happyV = happyV := happyStab_fix m
  have hSherm : Sᴴ = S := pauli5_herm (happyStabIdx m)
  have hanti : pauli5 p * S = -(S * pauli5 p) := by
    have := pauli5_comm p (happyStabIdx m)
    simpa [S, hm] using this
  have hneg : happyVᴴ * pauli5 p * happyV = -(happyVᴴ * pauli5 p * happyV) := by
    calc happyVᴴ * pauli5 p * happyV
        = happyVᴴ * pauli5 p * (S * happyV) := by rw [hS]
      _ = happyVᴴ * (pauli5 p * S) * happyV := by simp [Matrix.mul_assoc]
      _ = happyVᴴ * (-(S * pauli5 p)) * happyV := by rw [hanti]
      _ = -((S * happyV)ᴴ * pauli5 p * happyV) := by
            rw [Matrix.conjTranspose_mul, hSherm]; simp [Matrix.mul_assoc]
      _ = -(happyVᴴ * pauli5 p * happyV) := by rw [hS]
  ext a b
  have hpt := congrFun (congrFun hneg a) b
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hpt ⊢
  have h2 : (2 : ℂ) * (happyVᴴ * pauli5 p * happyV) a b = 0 := by
    linear_combination hpt
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Fast O(1)-per-term computable Gaussian-integer evaluation of
`16 * (happyVᴴ * pauli5 p * happyV) a b`, short-circuiting immediately when `p`
anticommutes with any of the 4 `[[5,1,3]]` stabilizers. -/
def happyPauliGI (p : Fin 5 → Fin 4) (a b : Bool) : ℤ × ℤ :=
  let p0 := p 0
  let p1 := p 1
  let p2 := p 2
  let p3 := p 3
  let p4 := p 4
  if !commutesWithHappyStabs5 p0 p1 p2 p3 p4 then (0, 0)
  else
    giSumFin fun k : Fin 32 =>
      let vb := happyVInt32 k b
      if vb = 0 then (0, 0)
      else
        let va := happyVInt32 (pauli5Flip32 p0 p1 p2 p3 p4 k) a
        if va = 0 then (0, 0)
        else
          let ph0 := pauliPhaseGI p0 (k.1 / 16 % 2 = 1)
          let ph1 := pauliPhaseGI p1 (k.1 / 8 % 2 = 1)
          let ph2 := pauliPhaseGI p2 (k.1 / 4 % 2 = 1)
          let ph3 := pauliPhaseGI p3 (k.1 / 2 % 2 = 1)
          let ph4 := pauliPhaseGI p4 (k.1 % 2 = 1)
          let ph := giMul ph0 (giMul ph1 (giMul ph2 (giMul ph3 ph4)))
          giMul (va * vb, 0) ph

private theorem happyV_pauli5_eval (p : Fin 5 → Fin 4) (a b : Bool) :
    (happyVᴴ * pauli5 p * happyV) a b = (1 / 16 : ℂ) * giToC (happyPauliGI p a b) := by
  by_cases hcomm : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4) = false
  · have hz := happyV_pauli5_eq_zero_of_anticomm p hcomm
    rw [hz]
    simp [happyPauliGI, hcomm, giToC]
  · have hct : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4) = true := by
      cases hc : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4)
      · exact absurd hc hcomm
      · rfl
    have h1 : (happyVᴴ * pauli5 p * happyV) a b =
        ∑ y : Fin 5 → Bool, happyVᴴ a (pauli5Flip p y) * giToC (pauli5PhaseGI p y) * happyV y b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply]
      have hinner : ∑ x : Fin 5 → Bool, happyVᴴ a x * pauli5 p x y =
          happyVᴴ a (pauli5Flip p y) * giToC (pauli5PhaseGI p y) := by
        simp only [pauli5_apply]
        rw [Finset.sum_eq_single (pauli5Flip p y)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
    rw [h1]
    simp only [happyPauliGI, hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      giToC_giSumFin, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv bit5Equiv _ _ fun k => ?_
    have hbits := pauli5PhaseGI_bit5Equiv p k
    have hvb : happyVInt (bit5Equiv k) b = happyVInt32 k b := happyVInt_bit5Equiv k b
    have hva : happyVInt (pauli5Flip p (bit5Equiv k)) a =
        happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a := by
      rw [← bit5Equiv_pauli5Flip32, happyVInt_bit5Equiv]
    simp only [Matrix.conjTranspose_apply, happyV, Matrix.of_apply, star_mul, hvb, hva, hbits]
    have hstar4 : star ((1 / 4 : ℂ)) = (1 / 4 : ℂ) := by simp
    have hstarInt : star (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) =
        (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) := by simp
    rw [hstar4, hstarInt]
    by_cases h0b : happyVInt32 k b = 0
    · simp [h0b, giToC]
    · by_cases h0a : happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a = 0
      · simp [h0b, h0a, giToC]
      · simp only [h0b, h0a, ↓reduceIte, giToC_mul]
        have hre : giToC (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a * happyVInt32 k b, 0) =
            (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) * (happyVInt32 k b : ℂ) := by
          simp [giToC]
        rw [hre]
        ring

/-- `happyV` is an exact isometry (`happyVᴴ * happyV = 1`). -/
theorem happyV_isometry : happyVᴴ * happyV = 1 := by
  have hid : pauli5 (fun _ => 0) = 1 := by
    unfold pauli5
    simpa [pauliMat] using tensorN_one (n := 5)
  have hgi : ∀ a b : Bool, happyPauliGI (fun _ => 0) a b = if a = b then (16, 0) else (0, 0) := by
    decide
  ext a b
  have hmul : (happyVᴴ * happyV) a b = (happyVᴴ * pauli5 (fun _ => 0) * happyV) a b := by
    rw [hid, Matrix.mul_one]
  rw [hmul, happyV_pauli5_eval, hgi a b]
  cases a <;> cases b <;> simp [giToC]

/-! #### Exact 16-syndrome Knill–Laflamme conditions and CPTP recovery channel -/

/-- Index of the 16 weight-`≤ 1` single-qubit Pauli errors on 5 qubits:
`0 ↦ I`, `1 + 3*j + r ↦ pauli (r + 1)` on site `j`. -/
def happyErrIdx (α : Fin 16) : Fin 5 → Fin 4 :=
  if α.1 = 0 then fun _ => 0
  else
    let k := α.1 - 1
    fun i => if i.1 = k / 3 then ⟨k % 3 + 1, by omega⟩ else 0

/-- The 16 weight-`≤ 1` error operators `{I} ∪ {X_j, Y_j, Z_j}`. -/
def happyError (α : Fin 16) : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  pauli5 (happyErrIdx α)

private theorem happyError_herm (α : Fin 16) : (happyError α)ᴴ = happyError α :=
  pauli5_herm (happyErrIdx α)

private def rot5 (k : Fin 5) : (Fin 5 → Bool) ≃ (Fin 5 → Bool) where
  toFun x i := x (i + k)
  invFun x i := x (i - k)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem happySignInt_rot5 (k : Fin 5) (x : Fin 5 → Bool) :
    happySignInt (rot5 k x) = happySignInt x := by
  unfold happySignInt rot5
  fin_cases k <;> simp <;> ring_nf

private theorem happyVInt_rot5 (k : Fin 5) (x : Fin 5 → Bool) (b : Bool) :
    happyVInt (rot5 k x) b = happyVInt x b := by
  have hwt :
      (if rot5 k x 0 then 1 else 0) + (if rot5 k x 1 then 1 else 0) +
      (if rot5 k x 2 then 1 else 0) + (if rot5 k x 3 then 1 else 0) +
      (if rot5 k x 4 then 1 else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) +
      (if x 3 then 1 else 0) + (if x 4 then 1 else 0) := by
    unfold rot5; fin_cases k <;> simp <;> omega
  have hnot : (fun i : Fin 5 => !rot5 k x i) = rot5 k (fun i => !x i) := rfl
  unfold happyVInt
  dsimp only
  rw [hwt, hnot, happySignInt_rot5, happySignInt_rot5]

private def rot5ErrPerm (k : Fin 5) : Fin 16 ≃ Fin 16 where
  toFun α :=
    if h0 : α.1 = 0 then 0
    else
      let j : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
      let r : ℕ := (α.1 - 1) % 3
      ⟨1 + 3 * (j - k).1 + r, by have := (j - k).2; omega⟩
  invFun α :=
    if h0 : α.1 = 0 then 0
    else
      let j : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
      let r : ℕ := (α.1 - 1) % 3
      ⟨1 + 3 * (j + k).1 + r, by have := (j + k).2; omega⟩
  left_inv α := by fin_cases k <;> fin_cases α <;> decide
  right_inv α := by fin_cases k <;> fin_cases α <;> decide

private theorem happyErrIdx_rot5 (k : Fin 5) (α : Fin 16) (i : Fin 5) :
    happyErrIdx (rot5ErrPerm k α) i = happyErrIdx α (i + k) := by
  fin_cases k <;> fin_cases α <;> fin_cases i <;> decide

private theorem happy_kl_rot5 (k : Fin 5) (α β : Fin 16) :
    happyVᴴ * ((happyError (rot5ErrPerm k α))ᴴ * happyError (rot5ErrPerm k β)) * happyV =
    happyVᴴ * ((happyError α)ᴴ * happyError β) * happyV := by
  rw [happyError_herm, happyError_herm]
  ext a b
  have hVrot : ∀ x c, happyV ((rot5 k).symm x) c = happyV x c := fun x c => by
    have := happyVInt_rot5 k ((rot5 k).symm x) c
    simp only [Equiv.apply_symm_apply] at this
    simp [happyV, this]
  have hErot : ∀ (γ : Fin 16) x y,
      happyError (rot5ErrPerm k γ) x y = happyError γ ((rot5 k).symm x) ((rot5 k).symm y) := by
    intro γ x y
    simp only [happyError, pauli5, tensorN, Matrix.of_apply, happyErrIdx_rot5]
    exact Fintype.prod_equiv (Equiv.addRight k)
      (fun i => pauliMat (happyErrIdx γ (i + k)) (x i) (y i))
      (fun j => pauliMat (happyErrIdx γ j) ((rot5 k).symm x j) ((rot5 k).symm y j))
      (fun i => by simp [rot5])
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Fintype.sum_equiv (rot5 k).symm _ _ fun y => ?_
  rw [hVrot y b]
  have h1 :
      (∑ x, star (happyV x a) *
        ∑ z, happyError (rot5ErrPerm k α) x z * happyError (rot5ErrPerm k β) z y) =
      (∑ x, star (happyV x a) *
        ∑ z, happyError α x z * happyError β z ((rot5 k).symm y)) := by
    refine Fintype.sum_equiv (rot5 k).symm _ _ fun x => ?_
    rw [hVrot x a]
    have h2 :
        (∑ z, happyError (rot5ErrPerm k α) x z * happyError (rot5ErrPerm k β) z y) =
        (∑ z, happyError α ((rot5 k).symm x) z * happyError β z ((rot5 k).symm y)) := by
      refine Fintype.sum_equiv (rot5 k).symm _ _ fun z => ?_
      rw [hErot α x z, hErot β z y]
    rw [h2]
  rw [h1]

/-- **Exact 16-Syndrome Knill–Laflamme Conditions for `[[5,1,3]]`.**
For all `α, β : Fin 16`, `happyVᴴ * ((happyError α)ᴴ * happyError β) * happyV = δ_{α,β} 1`. -/
theorem happy_knill_laflamme (α β : Fin 16) :
    happyVᴴ * ((happyError α)ᴴ * happyError β) * happyV = if α = β then 1 else 0 := by
  have hbase : ∀ α₀ : Fin 4, ∀ β₀ : Fin 16,
      happyVᴴ * ((happyError ⟨α₀.1, by omega⟩)ᴴ * happyError β₀) * happyV =
      if (⟨α₀.1, by omega⟩ : Fin 16) = β₀ then 1 else 0 := by
    have hcheck : ∀ α₀ : Fin 4, ∀ β₀ : Fin 16, ∀ a b : Bool,
        giMul (pauli5MulPhase (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀))
          (happyPauliGI (pauli5MulOp (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) a b) =
        if α₀.1 = β₀.1 ∧ a = b then (16, 0) else (0, 0) := by
      decide
    intro α₀ β₀
    rw [happyError_herm, happyError, happyError, pauli5_mul]
    ext a b
    have hpull : (happyVᴴ * (giToC (pauli5MulPhase (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) •
          pauli5 (pauli5MulOp (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀))) * happyV) a b =
        giToC (pauli5MulPhase (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) *
          (happyVᴴ * pauli5 (pauli5MulOp (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) * happyV) a b := by
      simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hpull, happyV_pauli5_eval]
    have hre : giToC (pauli5MulPhase (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) *
        ((1 / 16 : ℂ) * giToC (happyPauliGI (pauli5MulOp (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) a b)) =
        (1 / 16 : ℂ) * giToC (giMul (pauli5MulPhase (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀))
          (happyPauliGI (pauli5MulOp (happyErrIdx ⟨α₀.1, by omega⟩) (happyErrIdx β₀)) a b)) := by
      rw [giToC_mul]; ring
    rw [hre, hcheck α₀ β₀ a b]
    by_cases hαβ : (⟨α₀.1, by omega⟩ : Fin 16) = β₀
    · have hv : α₀.1 = β₀.1 := congrArg Fin.val hαβ
      by_cases hab : a = b <;> simp [hv, hab, giToC, Matrix.one_apply]
    · have hv : α₀.1 ≠ β₀.1 := fun h => hαβ (Fin.ext h)
      simp [hαβ, hv, giToC]
  -- Reduce any `α : Fin 16` to `α₀ < 4` by cyclic shift!
  by_cases h0 : α.1 = 0
  · have hα : α = ⟨(0 : Fin 4).1, by omega⟩ := Fin.ext h0
    rw [hα]; exact hbase 0 β
  · let k : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
    let α₀ : Fin 4 := ⟨1 + (α.1 - 1) % 3, by omega⟩
    have hrot : rot5ErrPerm k α = ⟨α₀.1, by omega⟩ := by
      have hk : (⟨(α.1 - 1) / 3, by omega⟩ : Fin 5) - k = 0 := sub_self k
      ext
      simp only [rot5ErrPerm, Equiv.coe_fn_mk, h0, ↓reduceDIte, hk, Fin.val_zero, mul_zero,
        add_zero, α₀]
    rw [← happy_kl_rot5 k α β, hrot, hbase α₀ (rot5ErrPerm k β)]
    have hiff : (⟨α₀.1, by omega⟩ : Fin 16) = rot5ErrPerm k β ↔ α = β := by
      rw [← hrot]
      exact (rot5ErrPerm k).injective.eq_iff
    simp only [hiff]

/-- Syndrome recovery Kraus operators `K_α = P_code * E_αᴴ` for `[[5,1,3]]`. -/
noncomputable def happyKraus (α : Fin 16) : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  (happyV * happyVᴴ) * (happyError α)ᴴ

/-- Exact 16-Kraus syndrome recovery channel for `[[5,1,3]]`. -/
noncomputable def happyRecovery : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ →ₗ[ℂ]
    Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  ∑ α : Fin 16, conjMap (happyKraus α)

private theorem happy_proj_mul_self :
    (happyV * happyVᴴ) * (happyV * happyVᴴ) = happyV * happyVᴴ := by
  calc (happyV * happyVᴴ) * (happyV * happyVᴴ)
      = happyV * (happyVᴴ * happyV) * happyVᴴ := by simp [Matrix.mul_assoc]
    _ = happyV * happyVᴴ := by rw [happyV_isometry, Matrix.mul_one]

private def synEquiv : Fin 16 × Bool ≃ (Fin 5 → Bool) :=
  ({ toFun := fun p => ⟨2 * p.1.1 + if p.2 then 1 else 0, by split_ifs <;> omega⟩
     invFun := fun k => (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1))
     left_inv := fun ⟨a, b⟩ => by
       cases b
       · exact Prod.ext (Fin.ext (by dsimp; omega))
           (by dsimp; rw [decide_eq_false_iff_not]; omega)
       · exact Prod.ext (Fin.ext (by dsimp; omega))
           (by dsimp; rw [decide_eq_true_iff]; omega)
     right_inv := fun k => Fin.ext (by
       dsimp only
       by_cases h : k.1 % 2 = 1 <;> (simp [h]; omega)) } : Fin 16 × Bool ≃ Fin 32).trans bit5Equiv

private theorem happy_kraus_complete :
    ∑ α : Fin 16, (happyKraus α)ᴴ * happyKraus α = 1 := by
  let W : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
    Matrix.of fun x y => (happyError (synEquiv.symm y).1 * happyV) x (synEquiv.symm y).2
  have hW_left : Wᴴ * W = 1 := by
    ext y₁ y₂
    rw [Matrix.mul_apply]
    have hmul : ∑ x : Fin 5 → Bool, Wᴴ y₁ x * W x y₂ =
        (happyVᴴ * ((happyError (synEquiv.symm y₁).1)ᴴ * happyError (synEquiv.symm y₂).1) * happyV)
          (synEquiv.symm y₁).2 (synEquiv.symm y₂).2 := by
      have hassoc : happyVᴴ * ((happyError (synEquiv.symm y₁).1)ᴴ * happyError (synEquiv.symm y₂).1) *
            happyV =
          (happyError (synEquiv.symm y₁).1 * happyV)ᴴ * (happyError (synEquiv.symm y₂).1 * happyV) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      rfl
    rw [hmul, happy_knill_laflamme]
    by_cases hy : y₁ = y₂
    · subst hy; simp
    · have hne : synEquiv.symm y₁ ≠ synEquiv.symm y₂ := fun h => hy (synEquiv.symm.injective h)
      by_cases h1 : (synEquiv.symm y₁).1 = (synEquiv.symm y₂).1
      · have h2 : (synEquiv.symm y₁).2 ≠ (synEquiv.symm y₂).2 := fun h2 => hne (Prod.ext h1 h2)
        simp [hy, h1, h2]
      · simp [hy, h1]
  have hW_right : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_left
  have hterm : ∀ α : Fin 16, (happyKraus α)ᴴ * happyKraus α =
      (happyError α * happyV) * (happyError α * happyV)ᴴ := by
    intro α
    unfold happyKraus
    calc ((happyV * happyVᴴ) * (happyError α)ᴴ)ᴴ * ((happyV * happyVᴴ) * (happyError α)ᴴ)
        = happyError α * ((happyV * happyVᴴ) * (happyV * happyVᴴ)) * (happyError α)ᴴ := by
            simp [Matrix.mul_assoc]
      _ = (happyError α * happyV) * (happyError α * happyV)ᴴ := by
            rw [happy_proj_mul_self]; simp [Matrix.mul_assoc]
  rw [← hW_right]
  ext x z
  have hentry : ∀ α : Fin 16, ((happyError α * happyV) * (happyError α * happyV)ᴴ) x z =
      ∑ b : Bool, (happyError α * happyV) x b * star ((happyError α * happyV) z b) := fun α => by
    rw [Matrix.mul_apply]; rfl
  simp only [hterm, Matrix.sum_apply, hentry]
  rw [← Fintype.sum_prod_type', Matrix.mul_apply]
  refine Fintype.sum_equiv synEquiv _ _ fun p => ?_
  simp [W, Matrix.conjTranspose_apply]

/-- `happyRecovery` is a lawful `Anamnesis.IsChannel`. -/
theorem isChannel_happyRecovery : IsChannel happyRecovery where
  cp := isCompletelyPositive_of_kraus happyKraus happyRecovery
    (fun X => by simp [happyRecovery, conjMap])
  tp X := by
    change (∑ α : Fin 16, conjMap (happyKraus α) X).trace = X.trace
    rw [Matrix.trace_sum]
    have htr : ∑ α : Fin 16, (conjMap (happyKraus α) X).trace =
        ((∑ α : Fin 16, (happyKraus α)ᴴ * happyKraus α) * X).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ => trace_conjMap (happyKraus α) X
    rw [htr, happy_kraus_complete, Matrix.one_mul]

/-- `happyRecovery` maps every operator strictly inside the `[[5,1,3]]` code space. -/
theorem happyRecovery_lands_in_code (X : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ) :
    (happyV * happyVᴴ) * happyRecovery X * (happyV * happyVᴴ) = happyRecovery X := by
  change (happyV * happyVᴴ) * (∑ α : Fin 16, happyKraus α * X * (happyKraus α)ᴴ) *
      (happyV * happyVᴴ) = ∑ α : Fin 16, happyKraus α * X * (happyKraus α)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold happyKraus
  calc (happyV * happyVᴴ) * (((happyV * happyVᴴ) * (happyError α)ᴴ) * X *
          ((happyV * happyVᴴ) * (happyError α)ᴴ)ᴴ) * (happyV * happyVᴴ)
      = ((happyV * happyVᴴ) * (happyV * happyVᴴ)) * (happyError α)ᴴ * X * happyError α *
          ((happyV * happyVᴴ) * (happyV * happyVᴴ)) := by
            simp [Matrix.mul_assoc]
    _ = (happyV * happyVᴴ) * (happyError α)ᴴ * X * ((happyV * happyVᴴ) * (happyError α)ᴴ)ᴴ := by
            rw [happy_proj_mul_self]; simp [Matrix.mul_assoc]

private theorem happy_induced_kraus (U : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ) :
    inducedLogicalChannel happyV happyRecovery (conjMap U) =
      ∑ α : Fin 16, conjMap (happyVᴴ * (happyError α)ᴴ * U * happyV) := by
  ext X a b
  have hmat :
      happyVᴴ * (∑ α : Fin 16, happyKraus α * (U * (happyV * X * happyVᴴ) * Uᴴ) * (happyKraus α)ᴴ) *
        happyVᴴᴴ =
      ∑ α : Fin 16, (happyVᴴ * (happyError α)ᴴ * U * happyV) * X *
        (happyVᴴ * (happyError α)ᴴ * U * happyV)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : happyVᴴ * happyKraus α = happyVᴴ * (happyError α)ᴴ := by
      unfold happyKraus
      calc happyVᴴ * ((happyV * happyVᴴ) * (happyError α)ᴴ)
          = (happyVᴴ * happyV) * happyVᴴ * (happyError α)ᴴ := by simp [Matrix.mul_assoc]
        _ = happyVᴴ * (happyError α)ᴴ := by rw [happyV_isometry, Matrix.one_mul]
    have h2 : (happyKraus α)ᴴ * happyV = happyError α * happyV := by
      unfold happyKraus
      calc ((happyV * happyVᴴ) * (happyError α)ᴴ)ᴴ * happyV
          = happyError α * happyV * (happyVᴴ * happyV) := by simp [Matrix.mul_assoc]
        _ = happyError α * happyV := by rw [happyV_isometry, Matrix.mul_one]
    rw [Matrix.conjTranspose_conjTranspose]
    calc happyVᴴ * (happyKraus α * (U * (happyV * X * happyVᴴ) * Uᴴ) * (happyKraus α)ᴴ) * happyV
        = (happyVᴴ * happyKraus α) * U * happyV * X * happyVᴴ * Uᴴ * ((happyKraus α)ᴴ * happyV) := by
            simp [Matrix.mul_assoc]
      _ = (happyVᴴ * (happyError α)ᴴ * U * happyV) * X *
            (happyVᴴ * (happyError α)ᴴ * U * happyV)ᴴ := by
            rw [h1, h2]; simp [Matrix.mul_assoc]
  exact congrFun (congrFun hmat a) b

/-! #### Production Clifford tick `K = S H` and exact 32-pattern channel evaluation -/

/-- Integer-scaled Clifford gate `√2 · (S H) = [[1, 1], [i, -i]]` on `Bool`. -/
def cliffordKGI (a b : Bool) : ℤ × ℤ :=
  if !a then (1, 0) else if !b then (0, 1) else (0, -1)

/-- The exact production transversal Clifford tick `K = S H = (1/√2) [[1, 1], [i, -i]]`. -/
noncomputable def cliffordK : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun a b => giToC (cliffordKGI a b)

private lemma sqrt2_inv_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hsq]

theorem cliffordK_unitary : cliffordKᴴ * cliffordK = 1 := by
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, sqrt2_inv_sq]
  ext a b
  rw [Matrix.mul_apply]
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  simp only [Matrix.conjTranspose_apply, cliffordK, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul, hstar]
  cases a <;> cases b <;>
    simp [cliffordKGI, giToC] <;>
    (ring_nf; rw [hsq2, Complex.I_sq]; norm_num)

/-- Pauli expansion weight `w(0) = 1, w(1) = w(2) = w(3) = i` for `cliffordK`. -/
def kWeightGI (r : Fin 4) : ℤ × ℤ :=
  if r.1 = 0 then (1, 0) else (0, 1)

/-- Pauli expansion weight `w*(0) = 1, w*(1) = w*(2) = w*(3) = -i` for `cliffordKᴴ`. -/
def kConjWeightGI (r : Fin 4) : ℤ × ℤ :=
  if r.1 = 0 then (1, 0) else (0, -1)

private theorem cliffordK_pauli_decomp :
    cliffordK = (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
      ∑ r : Fin 4, giToC (kWeightGI r) • pauliMat r := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  ext a b
  simp only [cliffordK, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Fin.sum_univ_four]
  cases a <;> cases b <;>
    simp [cliffordKGI, kWeightGI, pauliMat, pauliX, pauliY, pauliZ, giToC] <;>
    (field_simp [hsq]; ring_nf; rw [Complex.I_sq]; ring)

private theorem cliffordK_conj_pauli_decomp :
    cliffordKᴴ = (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
      ∑ r : Fin 4, giToC (kConjWeightGI r) • pauliMat r := by
  conv_lhs => rw [cliffordK_pauli_decomp]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) =
      (1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) := by
    simp
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_smul, pauliMat_herm]
  fin_cases r <;> simp [kWeightGI, kConjWeightGI, giToC]

/-- Exact transversal Clifford intertwining `K^{\otimes 5} * happyV = happyV * (-K)`. -/
theorem happyV_transversal_K :
    tensorN (fun _ : Fin 5 => cliffordK) * happyV = happyV * (-cliffordK) := by
  let k5GI (k m : Fin 32) : ℤ × ℤ :=
    let x := bit5Equiv k
    let y := bit5Equiv m
    giMul (cliffordKGI (x 0) (y 0))
      (giMul (cliffordKGI (x 1) (y 1))
        (giMul (cliffordKGI (x 2) (y 2))
          (giMul (cliffordKGI (x 3) (y 3)) (cliffordKGI (x 4) (y 4)))))
  have hcheck : ∀ k : Fin 32, ∀ b : Bool,
      giSumFin (fun m : Fin 32 => giMul (k5GI k m) (happyVInt32 m b, 0)) =
      giAdd (giMul (-4 * happyVInt32 k true, 0) (cliffordKGI true b))
        (giMul (-4 * happyVInt32 k false, 0) (cliffordKGI false b)) := by
    decide
  ext x b
  have hk : bit5Equiv (bit5Equiv.symm x) = x := bit5Equiv.apply_symm_apply x
  have hpt := hcheck (bit5Equiv.symm x) b
  have hLHS : (tensorN (fun _ : Fin 5 => cliffordK) * happyV) x b =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 16 : ℂ) *
        giToC (giSumFin fun m : Fin 32 => giMul (k5GI (bit5Equiv.symm x) m) (happyVInt32 m b, 0)) := by
    rw [Matrix.mul_apply, giToC_giSumFin, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv bit5Equiv _ _ fun m => ?_
    simp only [tensorN, Matrix.of_apply, cliffordK, Matrix.smul_apply, smul_eq_mul, happyV,
      Fin.prod_univ_five, k5GI, hk, giToC_mul, happyVInt_bit5Equiv]
    have hpow : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4 : ℂ) := by
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [sqrt2_inv_sq]
        _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4 : ℂ) := by norm_num; ring
    have hgiInt : giToC (happyVInt32 m b, 0) = (happyVInt32 m b : ℂ) := by simp [giToC]
    rw [hgiInt]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 16 : ℂ) *
          (giToC (cliffordKGI (x 0) (bit5Equiv m 0)) *
            (giToC (cliffordKGI (x 1) (bit5Equiv m 1)) *
              (giToC (cliffordKGI (x 2) (bit5Equiv m 2)) *
                (giToC (cliffordKGI (x 3) (bit5Equiv m 3)) *
                  giToC (cliffordKGI (x 4) (bit5Equiv m 4))))) *
            (happyVInt32 m b : ℂ))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4 : ℂ)) * (1 / 4 : ℂ) *
            (giToC (cliffordKGI (x 0) (bit5Equiv m 0)) *
              giToC (cliffordKGI (x 1) (bit5Equiv m 1)) *
              giToC (cliffordKGI (x 2) (bit5Equiv m 2)) *
              giToC (cliffordKGI (x 3) (bit5Equiv m 3)) *
              giToC (cliffordKGI (x 4) (bit5Equiv m 4)) *
              (happyVInt32 m b : ℂ)) := by ring
      _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (1 / 4 : ℂ) *
            (giToC (cliffordKGI (x 0) (bit5Equiv m 0)) *
              giToC (cliffordKGI (x 1) (bit5Equiv m 1)) *
              giToC (cliffordKGI (x 2) (bit5Equiv m 2)) *
              giToC (cliffordKGI (x 3) (bit5Equiv m 3)) *
              giToC (cliffordKGI (x 4) (bit5Equiv m 4)) *
              (happyVInt32 m b : ℂ)) := by rw [← hpow]
      _ = _ := by ring
  rw [hLHS, hpt, giToC_add, giToC_mul, giToC_mul]
  rw [Matrix.mul_apply, Fintype.sum_bool]
  have hvT : happyVInt x true = happyVInt32 (bit5Equiv.symm x) true := by
    rw [← happyVInt_bit5Equiv, hk]
  have hvF : happyVInt x false = happyVInt32 (bit5Equiv.symm x) false := by
    rw [← happyVInt_bit5Equiv, hk]
  simp only [happyV, cliffordK, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    hvT, hvF, giToC, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
  ring

/-- Induced bulk qubit channel of the `[[5,1,3]]` HaPPY code under freeze pattern `frozen`. -/
noncomputable def happyChannel (frozen : Finset (Fin 5)) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  inducedLogicalChannel happyV happyRecovery (conjMap (qubitTick cliffordK frozen))

theorem isChannel_happyChannel (frozen : Finset (Fin 5)) :
    IsChannel (happyChannel frozen) := by
  have htick_iso : (qubitTick cliffordK frozen)ᴴ * qubitTick cliffordK frozen = 1 := by
    unfold qubitTick
    rw [tensorN_conjTranspose, tensorN_mul]
    have h1 : (fun i : Fin 5 => (if i ∈ frozen then (1 : Matrix Bool Bool ℂ) else cliffordK)ᴴ *
        (if i ∈ frozen then 1 else cliffordK)) = fun _ => 1 := by
      funext i; by_cases hi : i ∈ frozen <;> simp [hi, cliffordK_unitary]
    rw [h1, tensorN_one]
  exact isChannel_inducedLogicalChannel happyV happyV_isometry isChannel_happyRecovery
    (isChannel_conjMap_of_isometry _ htick_iso) happyRecovery_lands_in_code

/-- Pauli-twirl identity for the qubit completely depolarizing channel:
`depolChannel Bool = (1/4) • (conjMap 1 + conjMap X + conjMap Y + conjMap Z)`. -/
theorem depolChannel_eq_pauli_avg :
    depolChannel Bool =
      (1 / 4 : ℂ) • (conjMap (1 : Matrix Bool Bool ℂ) + conjMap pauliX +
        conjMap pauliY + conjMap pauliZ) := by
  ext X a b
  simp only [depolChannel, traceSupplement_apply, Matrix.one_mul, Density.uniform_val,
    Fintype.card_bool, Nat.cast_ofNat, LinearMap.smul_apply, LinearMap.add_apply, conjMap_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag,
    Fintype.sum_bool, smul_eq_mul]
  cases a <;> cases b <;>
    simp [pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply] <;>
    (ring_nf; rw [Complex.I_sq]; ring)

private theorem depolChannel_comp_unitary (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    depolChannel Bool ∘ₗ conjMap U = depolChannel Bool := by
  ext X a b
  simp only [LinearMap.comp_apply, depolChannel, traceSupplement_apply, Matrix.one_mul,
    trace_conjMap, hU]

private theorem conjMap_smul (c : ℂ) (M : Matrix Bool Bool ℂ) :
    conjMap (c • M) = (c * star c) • conjMap M := by
  ext X a b
  simp only [conjMap_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem conjMap_neg (M : Matrix Bool Bool ℂ) : conjMap (-M) = conjMap M := by
  ext X a b
  simp [conjMap_apply]

private theorem conjMap_mul_right (A B : Matrix Bool Bool ℂ) :
    conjMap (A * B) = conjMap A ∘ₗ conjMap B := by
  ext X a b
  simp [conjMap_apply, Matrix.mul_assoc]

/-! #### Cyclic shift invariance of `happyChannel` -/

private theorem happyChannel_rot5 (k : Fin 5) (frozen : Finset (Fin 5)) :
    happyChannel (frozen.map ⟨fun i => i - k, fun a b h => by simpa using h⟩) =
      happyChannel frozen := by
  let f' := frozen.map ⟨fun i => i - k, fun a b h => by simpa using h⟩
  unfold happyChannel
  rw [happy_induced_kraus, happy_induced_kraus]
  have hkraus : ∀ α : Fin 16,
      happyVᴴ * (happyError (rot5ErrPerm k α))ᴴ * qubitTick cliffordK f' * happyV =
      happyVᴴ * (happyError α)ᴴ * qubitTick cliffordK frozen * happyV := by
    intro α
    rw [happyError_herm, happyError_herm]
    ext a b
    have hVrot : ∀ x c, happyV ((rot5 k).symm x) c = happyV x c := fun x c => by
      have := happyVInt_rot5 k ((rot5 k).symm x) c
      simp only [Equiv.apply_symm_apply] at this
      simp [happyV, this]
    have hErot : ∀ x y,
        happyError (rot5ErrPerm k α) x y = happyError α ((rot5 k).symm x) ((rot5 k).symm y) := by
      intro x y
      simp only [happyError, pauli5, tensorN, Matrix.of_apply, happyErrIdx_rot5]
      exact Fintype.prod_equiv (Equiv.addRight k)
        (fun i => pauliMat (happyErrIdx α (i + k)) (x i) (y i))
        (fun j => pauliMat (happyErrIdx α j) ((rot5 k).symm x j) ((rot5 k).symm y j))
        (fun i => by simp [rot5])
    have hTrot : ∀ x y,
        qubitTick cliffordK f' x y = qubitTick cliffordK frozen ((rot5 k).symm x) ((rot5 k).symm y) := by
      intro x y
      simp only [qubitTick, tensorN, Matrix.of_apply]
      refine Fintype.prod_equiv (Equiv.addRight k)
        (fun i => (if i ∈ f' then (1 : Matrix Bool Bool ℂ) else cliffordK) (x i) (y i))
        (fun j => (if j ∈ frozen then (1 : Matrix Bool Bool ℂ) else cliffordK)
          ((rot5 k).symm x j) ((rot5 k).symm y j))
        (fun i => ?_)
      have hmem : i ∈ f' ↔ i + k ∈ frozen := by
        simp only [f', Finset.mem_map]
        constructor
        · rintro ⟨j, hj, hji⟩
          change j - k = i at hji
          rw [← hji, sub_add_cancel]
          exact hj
        · intro h
          exact ⟨i + k, h, by change (i + k) - k = i; exact add_sub_cancel_right i k⟩
      have hrx : (rot5 k).symm x ((Equiv.addRight k) i) = x i := by simp [rot5]
      have hry : (rot5 k).symm y ((Equiv.addRight k) i) = y i := by simp [rot5]
      rw [hrx, hry]
      by_cases h : i + k ∈ frozen <;> simp [hmem, h]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Fintype.sum_equiv (rot5 k).symm _ _ fun y => ?_
    rw [hVrot y b]
    refine congrArg (· * _) ?_
    refine Fintype.sum_equiv (rot5 k).symm _ _ fun z => ?_
    rw [hTrot z y]
    refine congrArg (· * _) ?_
    refine Fintype.sum_equiv (rot5 k).symm _ _ fun x => ?_
    rw [hVrot x a, hErot x z]
  refine Fintype.sum_equiv (rot5ErrPerm k).symm _ _ fun α => ?_
  have := hkraus ((rot5ErrPerm k).symm α)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]

/-! #### Exact 1-site, 2-site, and all-32-subset `[[5,1,3]]` phase theorems -/

private def singleIdx (j : Fin 5) (r : Fin 4) : Fin 5 → Fin 4 :=
  fun i => if i = j then r else 0

private def singleErrAlpha (j : Fin 5) (r : Fin 4) : Fin 16 :=
  if r.1 = 0 then 0 else ⟨1 + 3 * j.1 + (r.1 - 1), by omega⟩

private theorem happyErrIdx_singleErrAlpha (j : Fin 5) (r : Fin 4) :
    happyErrIdx (singleErrAlpha j r) = singleIdx j r := by
  funext i; fin_cases j <;> fin_cases r <;> fin_cases i <;> decide

private theorem singleSite_decomp (j : Fin 5) (c : ℂ) (w : Fin 4 → ℤ × ℤ) :
    tensorN (fun i : Fin 5 => if i = j then c • ∑ r : Fin 4, giToC (w r) • pauliMat r else 1) =
    c • ∑ r : Fin 4, giToC (w r) • pauli5 (singleIdx j r) := by
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli5,
    singleIdx]
  have hprod : ∀ M : Matrix Bool Bool ℂ,
      (∏ i : Fin 5, (if i = j then M else (1 : Matrix Bool Bool ℂ)) (x i) (y i)) =
      M (x j) (y j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hprod]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hp : (∏ i : Fin 5, pauliMat (if i = j then r else 0) (x i) (y i)) =
      pauliMat r (x j) (y j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp only [hne, ↓reduceIte, pauliMat]
  rw [hp]; ring

private theorem happy_singleSite_eq_id (j : Fin 5) (c : ℂ) (w : Fin 4 → ℤ × ℤ)
    (hc : c * star c * (∑ r : Fin 4, giToC (w r) * star (giToC (w r))) = 1) :
    let U := tensorN fun i : Fin 5 =>
      if i = j then c • ∑ r : Fin 4, giToC (w r) • pauliMat r else 1
    ∀ M : Matrix Bool Bool ℂ,
      (∑ α : Fin 16, conjMap (happyVᴴ * (happyError α)ᴴ * U * happyV * M)) = conjMap M := by
  intro U M
  have hU : U = c • ∑ r : Fin 4, giToC (w r) • pauli5 (singleIdx j r) :=
    singleSite_decomp j c w
  have hL : ∀ α : Fin 16,
      happyVᴴ * (happyError α)ᴴ * U * happyV =
      ∑ r : Fin 4, (if α = singleErrAlpha j r then c * giToC (w r) else 0) •
        (1 : Matrix Bool Bool ℂ) := by
    intro α
    rw [hU]
    have hexp : happyVᴴ * (happyError α)ᴴ *
          (c • ∑ r : Fin 4, giToC (w r) • pauli5 (singleIdx j r)) * happyV =
        ∑ r : Fin 4, (c * giToC (w r)) •
          (happyVᴴ * ((happyError α)ᴴ * happyError (singleErrAlpha j r)) * happyV) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hEr : happyError (singleErrAlpha j r) = pauli5 (singleIdx j r) := by
        rw [happyError, happyErrIdx_singleErrAlpha]
      rw [hEr, smul_smul]; simp only [Matrix.mul_assoc]
    rw [hexp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [happy_knill_laflamme]
    by_cases h : α = singleErrAlpha j r <;> simp [h]
  have hinj : Function.Injective (singleErrAlpha j) := by
    intro r₁ r₂ h; fin_cases j <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [singleErrAlpha] at h ⊢
  have hL_simp : ∀ α : Fin 16,
      happyVᴴ * (happyError α)ᴴ * U * happyV * M =
      if h : ∃ r : Fin 4, α = singleErrAlpha j r then
        (c * giToC (w (Classical.choose h))) • M
      else 0 := by
    intro α
    rw [hL α]
    by_cases h : ∃ r : Fin 4, α = singleErrAlpha j r
    · simp only [h, ↓reduceDIte]
      let r₀ := Classical.choose h
      have hr₀ : α = singleErrAlpha j r₀ := Classical.choose_spec h
      rw [Finset.sum_eq_single r₀]
      · simp only [← hr₀, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul, r₀]
      · intro r _ hr
        have hne : α ≠ singleErrAlpha j r := fun heq => hr (hinj (heq.symm.trans hr₀))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      have h0 : ∑ r : Fin 4, (if α = singleErrAlpha j r then c * giToC (w r) else 0) •
          (1 : Matrix Bool Bool ℂ) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : α ≠ singleErrAlpha j r := fun heq => h ⟨r, heq⟩
        simp [hne]
      rw [h0, Matrix.zero_mul]
  simp only [hL_simp]
  have hsum_img :
      (∑ α : Fin 16, conjMap (if h : ∃ r : Fin 4, α = singleErrAlpha j r then
        (c * giToC (w (Classical.choose h))) • M else 0)) =
      ∑ r : Fin 4, conjMap ((c * giToC (w r)) • M) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Fin 16 => ∃ r : Fin 4, α = singleErrAlpha j r)]
    have hzero : ∑ α ∈ Finset.univ.filter (fun α : Fin 16 => ¬ ∃ r : Fin 4, α = singleErrAlpha j r),
        conjMap (if h : ∃ r : Fin 4, α = singleErrAlpha j r then
          (c * giToC (w (Classical.choose h))) • M else 0) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hn := (Finset.mem_filter.mp hα).2
      simp only [hn, ↓reduceDIte]; ext X a b; simp [conjMap]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ.filter fun α : Fin 16 => ∃ r : Fin 4, α = singleErrAlpha j r) =
        Finset.univ.image (singleErrAlpha j) := by
      ext α; simp [eq_comm]
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hex : ∃ r' : Fin 4, singleErrAlpha j r = singleErrAlpha j r' := ⟨r, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = r := hinj (Classical.choose_spec hex).symm
    rw [hch]
  rw [hsum_img]
  simp only [conjMap_smul, ← Finset.sum_smul]
  have hcoeff : ∑ r : Fin 4, c * giToC (w r) * star (c * giToC (w r)) = 1 := by
    calc ∑ r : Fin 4, c * giToC (w r) * star (c * giToC (w r))
        = c * star c * ∑ r : Fin 4, giToC (w r) * star (giToC (w r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [star_mul]; ring
      _ = 1 := hc
  rw [hcoeff, one_smul]

/-- Two-site Pauli string with `r` at site `a`, `s` at site `b`, and `I` elsewhere. -/
def twoSiteIdx (a b : Fin 5) (r s : Fin 4) : Fin 5 → Fin 4 :=
  fun i => if i = a then r else if i = b then s else 0

/-- Computable Gaussian-integer matrix of `16 * ∑_{r,s} w(r) w(s) Vᴴ E_αᴴ (P_r^a ⊗ P_s^b) V`. -/
def twoSiteSumGI (a b : Fin 5) (w : Fin 4 → ℤ × ℤ) (α : Fin 16) (u v : Bool) : ℤ × ℤ :=
  giSumFin fun p : Fin 16 =>
    let r : Fin 4 := ⟨p.1 / 4, by omega⟩
    let s : Fin 4 := ⟨p.1 % 4, by omega⟩
    let op := twoSiteIdx a b r s
    let coeff := giMul (giMul (w r) (w s)) (pauli5MulPhase (happyErrIdx α) op)
    giMul coeff (happyPauliGI (pauli5MulOp (happyErrIdx α) op) u v)

/-- Target entry of `16 * ph * pauliMat p` in `ℤ × ℤ`. -/
def pauli16TargetGI (p : Fin 4) (ph : ℤ × ℤ) (u v : Bool) : ℤ × ℤ :=
  if u = pauliFlip p v then giMul (16, 0) (giMul ph (pauliPhaseGI p v)) else (0, 0)

private theorem pauli16TargetGI_eq (M : Bool → Bool → ℤ × ℤ) (p : Fin 4) (ph : ℤ × ℤ)
    (hph : ph.1 * ph.1 + ph.2 * ph.2 = 1)
    (h : ∀ u v : Bool, M u v = pauli16TargetGI p ph u v) :
    giToC ph * star (giToC ph) = 1 ∧
      Matrix.of (fun u v => giToC (M u v)) = (16 : ℂ) • (giToC ph • pauliMat p) := by
  constructor
  · simp only [giToC, Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_I]
    have h1 : ((ph.1 : ℂ) + (ph.2 : ℂ) * Complex.I) * ((ph.1 : ℂ) + (ph.2 : ℂ) * -Complex.I) =
        ((ph.1 * ph.1 + ph.2 * ph.2 : ℤ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, hph]; simp
  · ext u v
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_apply, h u v,
      pauli16TargetGI]
    by_cases hu : u = pauliFlip p v
    · simp only [hu, ↓reduceIte, giToC_mul]
      have h16 : giToC (16, 0) = (16 : ℂ) := by simp [giToC]
      rw [h16]
    · simp [hu, giToC]

private theorem twoSite_decomp (a b : Fin 5) (hab : a ≠ b) (c : ℂ) (w : Fin 4 → ℤ × ℤ) :
    tensorN (fun i : Fin 5 =>
      if i = a ∨ i = b then c • ∑ r : Fin 4, giToC (w r) • pauliMat r else 1) =
    (c * c) • ∑ p : Fin 16,
      (giToC (w ⟨p.1 / 4, by omega⟩) * giToC (w ⟨p.1 % 4, by omega⟩)) •
        pauli5 (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩) := by
  let U1 : Matrix Bool Bool ℂ := c • ∑ r : Fin 4, giToC (w r) • pauliMat r
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli5,
    twoSiteIdx]
  let rest : ℂ := ∏ i ∈ (Finset.univ.erase a).erase b, (1 : Matrix Bool Bool ℂ) (x i) (y i)
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hL : (∏ i : Fin 5, (if i = a ∨ i = b then U1 else 1) (x i) (y i)) =
      U1 (x a) (y a) * U1 (x b) (y b) * rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    simp only [true_or, or_true, ↓reduceIte]
    rw [mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 := (Finset.mem_erase.mp hi).1
    have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hi1, hi2]
  have hRterm : ∀ r s : Fin 4,
      (∏ i : Fin 5, pauliMat (if i = a then r else if i = b then s else 0) (x i) (y i)) =
      pauliMat r (x a) (y a) * pauliMat s (x b) (y b) * rest := by
    intro r s
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    simp only [↓reduceIte, hab.symm]
    rw [mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 := (Finset.mem_erase.mp hi).1
    have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hi1, hi2, pauliMat]
  change (∏ i : Fin 5, (if i = a ∨ i = b then U1 else 1) (x i) (y i)) = _
  rw [hL]
  let e16 : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun p => ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun p => (⟨p.1 / 4, by omega⟩, ⟨p.1 % 4, by omega⟩)
      left_inv := fun ⟨r, s⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun p => Fin.ext (by simp; omega) }
  have hsum16 :
      ∑ p : Fin 16,
        giToC (w ⟨p.1 / 4, by omega⟩) * giToC (w ⟨p.1 % 4, by omega⟩) *
          ∏ i : Fin 5, pauliMat (if i = a then ⟨p.1 / 4, by omega⟩
            else if i = b then ⟨p.1 % 4, by omega⟩ else 0) (x i) (y i) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        giToC (w r) * giToC (w s) * (pauliMat r (x a) (y a) * pauliMat s (x b) (y b) * rest) := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e16 _ _ fun ⟨r, s⟩ => ?_
    have hr : (⟨(e16 (r, s)).1 / 4, by omega⟩ : Fin 4) = r := by
      ext; change (4 * r.1 + s.1) / 4 = r.1; omega
    have hs : (⟨(e16 (r, s)).1 % 4, by omega⟩ : Fin 4) = s := by
      ext; change (4 * r.1 + s.1) % 4 = s.1; omega
    simp only [hr, hs, hRterm]
  rw [hsum16]
  simp only [U1, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem happy_twoSite_depol_of_witness (a b : Fin 5) (hab : a ≠ b)
    (c : ℂ) (w : Fin 4 → ℤ × ℤ)
    (hc : (c * c) * star (c * c) = (1 / 16 : ℂ))
    (cls : Fin 16 → Fin 4) (ph : Fin 16 → ℤ × ℤ)
    (hph : ∀ α : Fin 16, (ph α).1 * (ph α).1 + (ph α).2 * (ph α).2 = 1)
    (hmatch : ∀ α : Fin 16, ∀ u v : Bool,
      twoSiteSumGI a b w α u v = pauli16TargetGI (cls α) (ph α) u v)
    (hc0 : (Finset.univ.filter fun α : Fin 16 => cls α = 0).card = 7)
    (hc1 : (Finset.univ.filter fun α : Fin 16 => cls α = 1).card = 3)
    (hc2 : (Finset.univ.filter fun α : Fin 16 => cls α = 2).card = 3)
    (hc3 : (Finset.univ.filter fun α : Fin 16 => cls α = 3).card = 3)
    (M : Matrix Bool Bool ℂ) (hM : Mᴴ * M = 1) :
    let U := tensorN fun i : Fin 5 =>
      if i = a ∨ i = b then c • ∑ r : Fin 4, giToC (w r) • pauliMat r else 1
    (∑ α : Fin 16, conjMap (happyVᴴ * (happyError α)ᴴ * U * happyV * M)) =
      (1 / 4 : ℂ) • conjMap M + (3 / 4 : ℂ) • depolChannel Bool := by
  intro U
  have hU := twoSite_decomp a b hab c w
  have hL : ∀ α : Fin 16,
      happyVᴴ * (happyError α)ᴴ * U * happyV =
      ((c * c) * (1 / 16 : ℂ)) • Matrix.of (fun u v => giToC (twoSiteSumGI a b w α u v)) := by
    intro α
    dsimp only [U]
    rw [hU]
    ext u v
    have hexp :
        (happyVᴴ * (happyError α)ᴴ *
          ((c * c) • ∑ p : Fin 16,
            (giToC (w ⟨p.1 / 4, by omega⟩) * giToC (w ⟨p.1 % 4, by omega⟩)) •
              pauli5 (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) * happyV) u v =
        (c * c) * ∑ p : Fin 16,
          (giToC (w ⟨p.1 / 4, by omega⟩) * giToC (w ⟨p.1 % 4, by omega⟩)) *
            (happyVᴴ * ((happyError α)ᴴ *
              pauli5 (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) * happyV) u v := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by simp [Matrix.mul_assoc]
    rw [hexp]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, twoSiteSumGI, giToC_giSumFin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [happyError_herm, happyError, pauli5_mul]
    have hpull : (happyVᴴ * (giToC (pauli5MulPhase (happyErrIdx α)
          (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) •
        pauli5 (pauli5MulOp (happyErrIdx α)
          (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩))) * happyV) u v =
      giToC (pauli5MulPhase (happyErrIdx α)
        (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) *
      (happyVᴴ * pauli5 (pauli5MulOp (happyErrIdx α)
        (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) * happyV) u v := by
      simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hpull, happyV_pauli5_eval, giToC_mul, giToC_mul, giToC_mul]
    ring
  have hterm : ∀ α : Fin 16,
      conjMap (happyVᴴ * (happyError α)ᴴ * U * happyV * M) =
      (1 / 16 : ℂ) • (conjMap (pauliMat (cls α)) ∘ₗ conjMap M) := by
    intro α
    obtain ⟨hph1, hmat⟩ := pauli16TargetGI_eq _ (cls α) (ph α) (hph α) (hmatch α)
    rw [hL α, hmat, smul_smul, smul_smul, Matrix.smul_mul, conjMap_smul, conjMap_mul_right]
    have hcoeff :
        ((c * c * (1 / 16 : ℂ) * 16 * giToC (ph α)) * star (c * c * (1 / 16 : ℂ) * 16 * giToC (ph α))) =
        (1 / 16 : ℂ) := by
      have hsimp : c * c * (1 / 16 : ℂ) * 16 * giToC (ph α) = (c * c) * giToC (ph α) := by ring
      rw [hsimp, star_mul]
      calc (c * c * giToC (ph α)) * (star (giToC (ph α)) * star (c * c))
          = ((c * c) * star (c * c)) * (giToC (ph α) * star (giToC (ph α))) := by ring
        _ = (1 / 16 : ℂ) * 1 := by rw [hc, hph1]
        _ = (1 / 16 : ℂ) := mul_one _
    rw [hcoeff]
  simp only [hterm]
  have hgroup :
      (∑ α : Fin 16, (1 / 16 : ℂ) • (conjMap (pauliMat (cls α)) ∘ₗ conjMap M)) =
      ∑ r : Fin 4, ((Finset.univ.filter fun α : Fin 16 => cls α = r).card : ℂ) •
        ((1 / 16 : ℂ) • (conjMap (pauliMat r) ∘ₗ conjMap M)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∑ α ∈ Finset.univ.filter (fun α : Fin 16 => cls α = r),
        (1 / 16 : ℂ) • (conjMap (pauliMat (cls α)) ∘ₗ conjMap M) =
      ∑ _α ∈ Finset.univ.filter (fun α : Fin 16 => cls α = r),
        (1 / 16 : ℂ) • (conjMap (pauliMat r) ∘ₗ conjMap M) :=
      Finset.sum_congr rfl fun α hα => by rw [(Finset.mem_filter.mp hα).2]
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hgroup]
  simp only [Fin.sum_univ_four, hc0, hc1, hc2, hc3, smul_smul, pauliMat]
  rw [depolChannel_eq_pauli_avg]
  ext X u v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, conjMap_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hdep : (depolChannel Bool ∘ₗ conjMap M) X = depolChannel Bool X := by
    rw [depolChannel_comp_unitary M hM]
  have hdep_pt := congrFun (congrFun hdep u) v
  rw [depolChannel_eq_pauli_avg] at hdep_pt
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, conjMap_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hdep_pt
  have h1m : (1 : Matrix Bool Bool ℂ) * (M * X * Mᴴ) * (1 : Matrix Bool Bool ℂ)ᴴ = M * X * Mᴴ := by
    simp
  rw [h1m] at hdep_pt ⊢
  linear_combination (3 / 4 : ℂ) * hdep_pt

private theorem kWeight_norm :
    let c : ℂ := (1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))
    c * star c * (∑ r : Fin 4, giToC (kWeightGI r) * star (giToC (kWeightGI r))) = 1 ∧
    (c * c) * star (c * c) = (1 / 16 : ℂ) := by
  intro c
  have hcs : c * star c = (1 / 4 : ℂ) := by
    have hstar : star c = (1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) := by simp [c]
    rw [hstar]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnum : (1 - Complex.I) * (1 + Complex.I) = 2 := by
      calc (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; norm_num
    calc c * ((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)))
        = ((1 - Complex.I) * (1 + Complex.I)) /
            (4 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))) := by
            simp only [c]; ring
      _ = 2 / (4 * 2) := by rw [hnum, hsq]
      _ = (1 / 4 : ℂ) := by norm_num
  have hsum : ∑ r : Fin 4, giToC (kWeightGI r) * star (giToC (kWeightGI r)) = 4 := by
    simp only [Fin.sum_univ_four, kWeightGI, giToC, Complex.star_def]
    norm_num
  refine ⟨by rw [hcs, hsum]; norm_num, ?_⟩
  rw [star_mul]
  calc c * c * (star c * star c) = (c * star c) * (c * star c) := by ring
    _ = (1 / 4 : ℂ) * (1 / 4 : ℂ) := by rw [hcs]
    _ = (1 / 16 : ℂ) := by norm_num

private theorem kConjWeight_norm :
    let c : ℂ := (1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))
    c * star c * (∑ r : Fin 4, giToC (kConjWeightGI r) * star (giToC (kConjWeightGI r))) = 1 ∧
    (c * c) * star (c * c) = (1 / 16 : ℂ) := by
  intro c
  have hcs : c * star c = (1 / 4 : ℂ) := by
    have hstar : star c = (1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) := by
      simp [c]; ring
    rw [hstar]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnum : (1 + Complex.I) * (1 - Complex.I) = 2 := by
      calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; norm_num
    calc c * ((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)))
        = ((1 + Complex.I) * (1 - Complex.I)) /
            (4 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))) := by
            simp only [c]; ring
      _ = 2 / (4 * 2) := by rw [hnum, hsq]
      _ = (1 / 4 : ℂ) := by norm_num
  have hsum : ∑ r : Fin 4, giToC (kConjWeightGI r) * star (giToC (kConjWeightGI r)) = 4 := by
    simp only [Fin.sum_univ_four, kConjWeightGI, giToC, Complex.star_def]
    norm_num
  refine ⟨by rw [hcs, hsum]; norm_num, ?_⟩
  rw [star_mul]
  calc c * c * (star c * star c) = (c * star c) * (c * star c) := by ring
    _ = (1 / 4 : ℂ) * (1 / 4 : ℂ) := by rw [hcs]
    _ = (1 / 16 : ℂ) := by norm_num

private def cls01 : Fin 16 → Fin 4
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => 0
  | ⟨9, _⟩ | ⟨10, _⟩ | ⟨15, _⟩ => 1
  | ⟨7, _⟩ | ⟨11, _⟩ | ⟨13, _⟩ => 2
  | _ => 3

private def cls02 : Fin 16 → Fin 4
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => 0
  | ⟨4, _⟩ | ⟨11, _⟩ | ⟨14, _⟩ => 1
  | ⟨5, _⟩ | ⟨12, _⟩ | ⟨15, _⟩ => 2
  | _ => 3

private def ph01 (isConj : Bool) (α : Fin 16) : ℤ × ℤ :=
  if 1 ≤ α.1 ∧ α.1 ≤ 6 then (if isConj then (0, -1) else (0, 1)) else (1, 0)

private def ph02 (isConj : Bool) (α : Fin 16) : ℤ × ℤ :=
  if (1 ≤ α.1 ∧ α.1 ≤ 3) ∨ (7 ≤ α.1 ∧ α.1 ≤ 9) then (if isConj then (0, -1) else (0, 1))
  else (1, 0)

private theorem happyChannel_pair_k3 (a b : Fin 5) (hab : a ≠ b)
    (cls : Fin 16 → Fin 4) (ph : Fin 16 → ℤ × ℤ)
    (hph : ∀ α : Fin 16, (ph α).1 * (ph α).1 + (ph α).2 * (ph α).2 = 1)
    (hmatch : ∀ α : Fin 16, ∀ u v : Bool,
      twoSiteSumGI a b kWeightGI α u v = pauli16TargetGI (cls α) (ph α) u v)
    (hc0 : (Finset.univ.filter fun α : Fin 16 => cls α = 0).card = 7)
    (hc1 : (Finset.univ.filter fun α : Fin 16 => cls α = 1).card = 3)
    (hc2 : (Finset.univ.filter fun α : Fin 16 => cls α = 2).card = 3)
    (hc3 : (Finset.univ.filter fun α : Fin 16 => cls α = 3).card = 3) :
    happyChannel ({a, b} : Finset (Fin 5))ᶜ =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool := by
  unfold happyChannel
  rw [happy_induced_kraus]
  have htick : qubitTick cliffordK ({a, b} : Finset (Fin 5))ᶜ =
      tensorN fun i : Fin 5 =>
        if i = a ∨ i = b then
          (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
            ∑ r : Fin 4, giToC (kWeightGI r) • pauliMat r
        else 1 := by
    unfold qubitTick
    congr 1; funext i
    rw [← cliffordK_pauli_decomp]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2]
  rw [htick]
  have hres := happy_twoSite_depol_of_witness a b hab _ kWeightGI kWeight_norm.2
    cls ph hph hmatch hc0 hc1 hc2 hc3 1 (by simp)
  simpa using hres

private theorem happyChannel_pair_k2 (a b : Fin 5) (hab : a ≠ b)
    (cls : Fin 16 → Fin 4) (ph : Fin 16 → ℤ × ℤ)
    (hph : ∀ α : Fin 16, (ph α).1 * (ph α).1 + (ph α).2 * (ph α).2 = 1)
    (hmatch : ∀ α : Fin 16, ∀ u v : Bool,
      twoSiteSumGI a b kConjWeightGI α u v = pauli16TargetGI (cls α) (ph α) u v)
    (hc0 : (Finset.univ.filter fun α : Fin 16 => cls α = 0).card = 7)
    (hc1 : (Finset.univ.filter fun α : Fin 16 => cls α = 1).card = 3)
    (hc2 : (Finset.univ.filter fun α : Fin 16 => cls α = 2).card = 3)
    (hc3 : (Finset.univ.filter fun α : Fin 16 => cls α = 3).card = 3) :
    happyChannel ({a, b} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool := by
  unfold happyChannel
  rw [happy_induced_kraus]
  let U2 := tensorN fun i : Fin 5 =>
    if i = a ∨ i = b then
      (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
        ∑ r : Fin 4, giToC (kConjWeightGI r) • pauliMat r
    else 1
  have htick : qubitTick cliffordK ({a, b} : Finset (Fin 5)) =
      U2 * tensorN (fun _ : Fin 5 => cliffordK) := by
    unfold qubitTick U2
    rw [tensorN_mul]
    congr 1; funext i
    rw [← cliffordK_conj_pauli_decomp]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2, cliffordK_unitary]
  have hmulV : ∀ α : Fin 16,
      happyVᴴ * (happyError α)ᴴ * qubitTick cliffordK ({a, b} : Finset (Fin 5)) * happyV =
      happyVᴴ * (happyError α)ᴴ * U2 * happyV * (-cliffordK) := by
    intro α
    rw [htick]
    calc happyVᴴ * (happyError α)ᴴ * (U2 * tensorN (fun _ : Fin 5 => cliffordK)) * happyV
        = happyVᴴ * (happyError α)ᴴ * U2 * (tensorN (fun _ : Fin 5 => cliffordK) * happyV) := by
            simp [Matrix.mul_assoc]
      _ = happyVᴴ * (happyError α)ᴴ * U2 * (happyV * (-cliffordK)) := by rw [happyV_transversal_K]
      _ = happyVᴴ * (happyError α)ᴴ * U2 * happyV * (-cliffordK) := by simp [Matrix.mul_assoc]
  simp only [hmulV]
  have hnegU : (-cliffordK)ᴴ * (-cliffordK) = 1 := by simp [cliffordK_unitary]
  have hres := happy_twoSite_depol_of_witness a b hab _ kConjWeightGI kConjWeight_norm.2
    cls ph hph hmatch hc0 hc1 hc2 hc3 (-cliffordK) hnegU
  rw [conjMap_neg] at hres
  exact hres

private theorem pair_cyclic_class (S : Finset (Fin 5)) (hcard : S.card = 2) :
    ∃ k : Fin 5,
      S = (({0, 1} : Finset (Fin 5)).map ⟨fun i => i - k, fun a b h => by simpa using h⟩) ∨
      S = (({0, 2} : Finset (Fin 5)).map ⟨fun i => i - k, fun a b h => by simpa using h⟩) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  fin_cases a <;> fin_cases b
  all_goals
    try exact absurd rfl hab
  · exact ⟨0, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨0, Or.inl (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨4, Or.inr (by decide)⟩
  · exact ⟨1, Or.inr (by decide)⟩
  · exact ⟨0, Or.inr (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨3, Or.inr (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨4, Or.inr (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨2, Or.inl (by decide)⟩
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨1, Or.inr (by decide)⟩
  · exact ⟨3, Or.inr (by decide)⟩
  · exact ⟨2, Or.inl (by decide)⟩

/-- **Exact Three-Phase Bulk Channel Theorem for the `[[5,1,3]]` HaPPY Code (All 32 Patterns).**
For every boundary freeze pattern `frozen : Finset (Fin 5)` under the production
Clifford tick `K = S H`:
- `frozen.card ≤ 1`: exact coherent bulk tick `conjMap cliffordK`;
- `frozen.card = 2`: exact stretched-horizon channel `(1/4) • conjMap cliffordK + (3/4) • depolChannel Bool`;
- `frozen.card = 3`: exact stretched-horizon channel `(1/4) • conjMap 1 + (3/4) • depolChannel Bool`;
- `frozen.card ≥ 4`: exact coherent bulk freeze `conjMap 1`. -/
theorem happy513_three_phase_channels (frozen : Finset (Fin 5)) :
    (frozen.card ≤ 1 → happyChannel frozen = conjMap cliffordK) ∧
    (frozen.card = 2 → happyChannel frozen =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool) ∧
    (frozen.card = 3 → happyChannel frozen =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) ∧
    (4 ≤ frozen.card → happyChannel frozen = conjMap (1 : Matrix Bool Bool ℂ)) := by
  have hk3_01 : happyChannel ({0, 1} : Finset (Fin 5))ᶜ =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool :=
    happyChannel_pair_k3 0 1 (by decide) cls01 (ph01 false)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk3_02 : happyChannel ({0, 2} : Finset (Fin 5))ᶜ =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool :=
    happyChannel_pair_k3 0 2 (by decide) cls02 (ph02 false)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk2_01 : happyChannel ({0, 1} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool :=
    happyChannel_pair_k2 0 1 (by decide) cls01 (ph01 true)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk2_02 : happyChannel ({0, 2} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool :=
    happyChannel_pair_k2 0 2 (by decide) cls02 (ph02 true)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hempty : frozen = ∅ := Finset.card_eq_zero.mp h0
      subst hempty
      unfold happyChannel
      rw [happy_induced_kraus]
      have htick : qubitTick cliffordK (∅ : Finset (Fin 5)) = tensorN (fun _ : Fin 5 => cliffordK) := by
        simp [qubitTick]
      have hterm : ∀ α : Fin 16,
          happyVᴴ * (happyError α)ᴴ * qubitTick cliffordK (∅ : Finset (Fin 5)) * happyV =
          if α = 0 then -cliffordK else 0 := by
        intro α
        rw [htick]
        calc happyVᴴ * (happyError α)ᴴ * tensorN (fun _ : Fin 5 => cliffordK) * happyV
            = happyVᴴ * (happyError α)ᴴ * (tensorN (fun _ : Fin 5 => cliffordK) * happyV) := by
                simp [Matrix.mul_assoc]
          _ = happyVᴴ * ((happyError α)ᴴ * happyError 0) * happyV * (-cliffordK) := by
                rw [happyV_transversal_K]
                have hE0 : happyError 0 = 1 := by
                  unfold happyError happyErrIdx pauli5
                  simpa [pauliMat] using tensorN_one (n := 5)
                rw [hE0, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (if α = 0 then 1 else 0) * (-cliffordK) := by rw [happy_knill_laflamme]
          _ = if α = 0 then -cliffordK else 0 := by split_ifs <;> simp
      simp only [hterm]
      rw [Finset.sum_eq_single 0]
      · simp [conjMap_neg]
      · intro α _ hα; simp [hα]; ext X a b; simp [conjMap]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      unfold happyChannel
      rw [happy_induced_kraus]
      let U1 := tensorN fun i : Fin 5 =>
        if i = j then (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
          ∑ r : Fin 4, giToC (kConjWeightGI r) • pauliMat r else 1
      have htick : qubitTick cliffordK {j} = U1 * tensorN (fun _ : Fin 5 => cliffordK) := by
        unfold qubitTick U1
        rw [tensorN_mul]
        congr 1; funext i
        rw [← cliffordK_conj_pauli_decomp]
        by_cases hi : i = j <;> simp [hi, cliffordK_unitary]
      have hmulV : ∀ α : Fin 16,
          happyVᴴ * (happyError α)ᴴ * qubitTick cliffordK {j} * happyV =
          happyVᴴ * (happyError α)ᴴ * U1 * happyV * (-cliffordK) := by
        intro α
        rw [htick]
        calc happyVᴴ * (happyError α)ᴴ * (U1 * tensorN (fun _ : Fin 5 => cliffordK)) * happyV
            = happyVᴴ * (happyError α)ᴴ * U1 * (tensorN (fun _ : Fin 5 => cliffordK) * happyV) := by
                simp [Matrix.mul_assoc]
          _ = happyVᴴ * (happyError α)ᴴ * U1 * happyV * (-cliffordK) := by
                rw [happyV_transversal_K]; simp [Matrix.mul_assoc]
      simp only [hmulV]
      rw [happy_singleSite_eq_id j _ kConjWeightGI kConjWeight_norm.1 (-cliffordK), conjMap_neg]
  · intro h2
    obtain ⟨k, hk | hk⟩ := pair_cyclic_class frozen h2
    · rw [hk, happyChannel_rot5, hk2_01]
    · rw [hk, happyChannel_rot5, hk2_02]
  · intro h3
    have hcomp : frozenᶜ.card = 2 := by
      have hsum : frozen.card + frozenᶜ.card = 5 := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    obtain ⟨k, hk | hk⟩ := pair_cyclic_class frozenᶜ hcomp
    · have hf : frozen = (({0, 1} : Finset (Fin 5))ᶜ).map
          ⟨fun i => i - k, fun a b h => by simpa using h⟩ := by
        ext x
        have hx : x ∈ frozen ↔ x ∉ frozenᶜ := by simp
        rw [hx, hk]
        simp only [Finset.mem_map, Finset.mem_compl]
        constructor
        · intro hnot
          refine ⟨x + k, ?_, by change (x + k) - k = x; exact add_sub_cancel_right x k⟩
          intro hmem
          exact hnot ⟨x + k, hmem, by change (x + k) - k = x; exact add_sub_cancel_right x k⟩
        · rintro ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
          have : z = y := by simpa using heq
          subst this
          exact hy hz
      rw [hf, happyChannel_rot5, hk3_01]
    · have hf : frozen = (({0, 2} : Finset (Fin 5))ᶜ).map
          ⟨fun i => i - k, fun a b h => by simpa using h⟩ := by
        ext x
        have hx : x ∈ frozen ↔ x ∉ frozenᶜ := by simp
        rw [hx, hk]
        simp only [Finset.mem_map, Finset.mem_compl]
        constructor
        · intro hnot
          refine ⟨x + k, ?_, by change (x + k) - k = x; exact add_sub_cancel_right x k⟩
          intro hmem
          exact hnot ⟨x + k, hmem, by change (x + k) - k = x; exact add_sub_cancel_right x k⟩
        · rintro ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
          have : z = y := by simpa using heq
          subst this
          exact hy hz
      rw [hf, happyChannel_rot5, hk3_02]
  · intro hge
    have hcomp : frozenᶜ.card ≤ 1 := by
      have hsum : frozen.card + frozenᶜ.card = 5 := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcomp with h0 | h1
    · have huniv : frozen = Finset.univ := by
        rw [← Finset.compl_empty, ← Finset.card_eq_zero.mp h0, compl_compl]
      subst huniv
      unfold happyChannel
      rw [happy_induced_kraus]
      have htick : qubitTick cliffordK (Finset.univ : Finset (Fin 5)) = 1 := by
        unfold qubitTick; simpa using tensorN_one (n := 5)
      have hterm : ∀ α : Fin 16,
          happyVᴴ * (happyError α)ᴴ * qubitTick cliffordK (Finset.univ : Finset (Fin 5)) * happyV =
          if α = 0 then 1 else 0 := by
        intro α
        rw [htick, Matrix.mul_one]
        have hE0 : happyError 0 = 1 := by
          unfold happyError happyErrIdx pauli5
          simpa [pauliMat] using tensorN_one (n := 5)
        have := happy_knill_laflamme α 0
        rwa [hE0, Matrix.mul_one] at this
      simp only [hterm]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ hα; simp [hα]; ext X a b; simp [conjMap]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hf : frozen = ({j} : Finset (Fin 5))ᶜ := by rw [← hj, compl_compl]
      subst hf
      unfold happyChannel
      rw [happy_induced_kraus]
      have htick : qubitTick cliffordK ({j} : Finset (Fin 5))ᶜ =
          tensorN fun i : Fin 5 =>
            if i = j then (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
              ∑ r : Fin 4, giToC (kWeightGI r) • pauliMat r else 1 := by
        unfold qubitTick
        congr 1; funext i
        rw [← cliffordK_pauli_decomp]
        by_cases hi : i = j <;> simp [hi]
      rw [htick]
      have hres := happy_singleSite_eq_id j _ kWeightGI kWeight_norm.1 1
      simpa using hres

private theorem cliffordK_nontrivial :
    conjMap cliffordK ≠ conjMap (1 : Matrix Bool Bool ℂ) := by
  intro heq
  have hpt := congrFun (congrFun (congrArg (fun Φ => Φ (unitMat false false)) heq) false) false
  simp [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cliffordK,
    unitMat, cliffordKGI, giToC] at hpt
  rw [sqrt2_inv_sq] at hpt
  norm_num at hpt

private theorem happy_horizon3_not_pure :
    ¬ IsPure (choiState (happyChannel ({2, 3, 4} : Finset (Fin 5)))
      (isChannel_happyChannel ({2, 3, 4} : Finset (Fin 5)))) := by
  intro hpure
  have hch : happyChannel ({2, 3, 4} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool :=
    (happy513_three_phase_channels {2, 3, 4}).2.2.1 (by decide)
  have hchoi_val : ∀ (a b a' b' : Bool),
      (choiState (happyChannel ({2, 3, 4} : Finset (Fin 5)))
        (isChannel_happyChannel ({2, 3, 4} : Finset (Fin 5)))).val (a, b) (a', b') =
      (1 / 4 : ℂ) * (bellState Bool).val (a, b) (a', b') +
        (3 / 4 : ℂ) * (Density.uniform (Bool × Bool)).val (a, b) (a', b') := by
    intro a b a' b'
    rw [choiState_apply, hch]
    have h1 : (choiState (conjMap (1 : Matrix Bool Bool ℂ))
        (isChannel_conjMap_of_isometry 1 (by simp))).val (a, b) (a', b') =
        (bellState Bool).val (a, b) (a', b') := by
      rw [choiState_apply, bellState_apply]
      cases a <;> cases b <;> cases a' <;> cases b' <;> simp [conjMap_apply, unitMat]
    have h2 : (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val (a, b) (a', b') =
        (Density.uniform (Bool × Bool)).val (a, b) (a', b') := by
      rw [choiState_depolChannel]
    rw [← h1, ← h2, choiState_apply, choiState_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hmul := congrFun (congrFun hpure.mul_self (false, false)) (false, false)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hmul
  simp only [Fintype.sum_bool, hchoi_val, bellState_apply, Density.uniform_val, Matrix.smul_apply,
    Matrix.one_apply, Fintype.card_bool, Fintype.card_prod, Nat.cast_ofNat, smul_eq_mul] at hmul
  norm_num at hmul

private theorem happy_horizon2_not_pure :
    ¬ IsPure (choiState (happyChannel ({0, 1} : Finset (Fin 5)))
      (isChannel_happyChannel ({0, 1} : Finset (Fin 5)))) := by
  intro hpure
  have hch : happyChannel ({0, 1} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool :=
    (happy513_three_phase_channels {0, 1}).2.1 (by decide)
  have hcomp : conjMap cliffordKᴴ ∘ₗ happyChannel ({0, 1} : Finset (Fin 5)) =
      happyChannel ({2, 3, 4} : Finset (Fin 5)) := by
    have h3 : happyChannel ({2, 3, 4} : Finset (Fin 5)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool :=
      (happy513_three_phase_channels {2, 3, 4}).2.2.1 (by decide)
    rw [hch, h3]
    ext X a b
    have hK_mul : conjMap cliffordKᴴ (conjMap cliffordK X) = X := by
      simp only [conjMap_apply, Matrix.conjTranspose_conjTranspose]
      calc cliffordKᴴ * (cliffordK * X * cliffordKᴴ) * cliffordK
          = (cliffordKᴴ * cliffordK) * X * (cliffordKᴴ * cliffordK) := by simp [Matrix.mul_assoc]
        _ = X := by rw [cliffordK_unitary, Matrix.one_mul, Matrix.mul_one]
    have hK_dep : conjMap cliffordKᴴ (depolChannel Bool X) = depolChannel Bool X := by
      simp only [depolChannel, traceSupplement_apply, Matrix.one_mul, Density.uniform_val,
        conjMap_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
        cliffordK_unitary]
    have h1X : conjMap (1 : Matrix Bool Bool ℂ) X = X := by simp [conjMap_apply]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hK_mul, hK_dep, h1X]
  apply happy_horizon3_not_pure
  obtain ⟨ψ, hψ⟩ := hpure
  refine ⟨((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ) *ᵥ ψ, ?_⟩
  have hchoi_eq : (choiState (happyChannel ({2, 3, 4} : Finset (Fin 5)))
      (isChannel_happyChannel ({2, 3, 4} : Finset (Fin 5)))).val =
      ampliate Bool (conjMap cliffordKᴴ)
        (choiState (happyChannel ({0, 1} : Finset (Fin 5)))
          (isChannel_happyChannel ({0, 1} : Finset (Fin 5)))).val := by
    change ampliate Bool (happyChannel {2, 3, 4}) (bellState Bool).val =
      ampliate Bool (conjMap cliffordKᴴ) (ampliate Bool (happyChannel {0, 1}) (bellState Bool).val)
    rw [← LinearMap.comp_apply, ← ampliate_comp, hcomp]
  rw [hchoi_eq, hψ, ampliate_conjMap]
  change ((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ) * Matrix.vecMulVec ψ (star ψ) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ)ᴴ = _
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Unconditional Three-Zone Channel Separation on the Actual `[[5,1,3]]` HaPPY Code.**
Discharges *every* hypothesis of `QuantumChannel.three_zone_channel_separation`
without assuming a mixed horizon channel:
1. All three zones (`k = 5` freeze, `k = 3` and `k = 2` stretched-horizon channels,
   and `k = 0` coherent tick) preserve the maximally mixed internal wire marginal `I / 2`.
2. Both `k = 3` and `k = 2` stretched-horizon channels have strictly non-pure Choi states.
3. Exact freeze, stretched horizon (`k = 3` and `k = 2`), and coherent tick are all
   pairwise distinct at both the channel and normalized Choi-state levels. -/
theorem happy513_unconditional_three_zone_separation :
    let Φ_freeze := happyChannel Finset.univ
    let Φ_hor3 := happyChannel ({2, 3, 4} : Finset (Fin 5))
    let Φ_hor2 := happyChannel ({0, 1} : Finset (Fin 5))
    let Φ_tick := happyChannel ∅
    -- 1. All four preserve the maximally mixed internal wire marginal I/2
    Φ_freeze (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    Φ_hor3 (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    Φ_hor2 (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    Φ_tick (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    -- 2. Non-purity of both stretched-horizon Choi states
    ¬ IsPure (choiState Φ_hor3 (isChannel_happyChannel _)) ∧
    ¬ IsPure (choiState Φ_hor2 (isChannel_happyChannel _)) ∧
    -- 3. Pairwise channel + Choi separation (freeze vs horizon vs tick)
    (Φ_freeze ≠ Φ_hor3 ∧ Φ_tick ≠ Φ_hor3 ∧ Φ_freeze ≠ Φ_tick ∧
      choiState Φ_freeze (isChannel_happyChannel _) ≠ choiState Φ_hor3 (isChannel_happyChannel _) ∧
      choiState Φ_tick (isChannel_happyChannel _) ≠ choiState Φ_hor3 (isChannel_happyChannel _) ∧
      choiState Φ_freeze (isChannel_happyChannel _) ≠ choiState Φ_tick (isChannel_happyChannel _)) ∧
    (Φ_freeze ≠ Φ_hor2 ∧ Φ_tick ≠ Φ_hor2 ∧
      choiState Φ_freeze (isChannel_happyChannel _) ≠ choiState Φ_hor2 (isChannel_happyChannel _) ∧
      choiState Φ_tick (isChannel_happyChannel _) ≠ choiState Φ_hor2 (isChannel_happyChannel _)) := by
  have hfr : happyChannel Finset.univ = conjMap (1 : Matrix Bool Bool ℂ) :=
    (happy513_three_phase_channels Finset.univ).2.2.2 (by decide)
  have htk : happyChannel ∅ = conjMap cliffordK :=
    (happy513_three_phase_channels ∅).1 (by decide)
  have hh3 : happyChannel ({2, 3, 4} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool :=
    (happy513_three_phase_channels {2, 3, 4}).2.2.1 (by decide)
  have hh2 : happyChannel ({0, 1} : Finset (Fin 5)) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool :=
    (happy513_three_phase_channels {0, 1}).2.1 (by decide)
  have hK_unif : conjMap cliffordK (Density.uniform Bool).val = (Density.uniform Bool).val := by
    have hK_right : cliffordK * cliffordKᴴ = 1 := mul_eq_one_comm.mp cliffordK_unitary
    simp [conjMap_apply, Density.uniform_val, hK_right]
  have h1_unif : conjMap (1 : Matrix Bool Bool ℂ) (Density.uniform Bool).val =
      (Density.uniform Bool).val := by simp [conjMap_apply]
  have hsep3 := three_zone_channel_separation cliffordK cliffordK_unitary cliffordK_nontrivial
    (happyChannel {2, 3, 4}) (isChannel_happyChannel _) happy_horizon3_not_pure
  have hsep2 := three_zone_channel_separation cliffordK cliffordK_unitary cliffordK_nontrivial
    (happyChannel {0, 1}) (isChannel_happyChannel _) happy_horizon2_not_pure
  have hchoi_fr : choiState (happyChannel Finset.univ) (isChannel_happyChannel _) =
      choiState (conjMap (1 : Matrix Bool Bool ℂ)) (isChannel_conjMap_of_isometry 1 (by simp)) :=
    (choiState_eq_iff _ _).mpr hfr
  have hchoi_tk : choiState (happyChannel ∅) (isChannel_happyChannel _) =
      choiState (conjMap cliffordK) (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) :=
    (choiState_eq_iff _ _).mpr htk
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, happy_horizon3_not_pure, happy_horizon2_not_pure, ?_, ?_⟩
  · rw [hfr, h1_unif]
  · rw [hh3]; simp only [LinearMap.add_apply, LinearMap.smul_apply, h1_unif,
      depolChannel_preserves_uniform]; rw [← add_smul]; norm_num
  · rw [hh2]; simp only [LinearMap.add_apply, LinearMap.smul_apply, hK_unif,
      depolChannel_preserves_uniform]; rw [← add_smul]; norm_num
  · rw [htk, hK_unif]
  · refine ⟨by rw [hfr]; exact hsep3.1, by rw [htk]; exact hsep3.2.1,
      by rw [hfr, htk]; exact hsep3.2.2.1, by rw [hchoi_fr]; exact hsep3.2.2.2.1,
      by rw [hchoi_tk]; exact hsep3.2.2.2.2.1, by rw [hchoi_fr, hchoi_tk]; exact hsep3.2.2.2.2.2⟩
  · refine ⟨by rw [hfr]; exact hsep2.1, by rw [htk]; exact hsep2.2.1,
      by rw [hchoi_fr]; exact hsep2.2.2.2.1, by rw [hchoi_tk]; exact hsep2.2.2.2.2.1⟩

end Happy513

end Quantum
end Parallaxis
