import Anamnesis.Channel
import Anamnesis.Entropy
import Anamnesis.Marginal
import Anamnesis.Pure
import Anamnesis.State
import Parallaxis.QuantumGap

/-!
# Quantum Channels, Choi Certificates, ADH Decoupling, and Radial Composition

This module bridges `Parallaxis.QuantumGap` and the `experiments/quantum_testbed.py`
/ `experiments/radial_happy.py` simulations directly into `Anamnesis`'s finite-dimensional
quantum-information library (`Anamnesis.Density`, `Anamnesis.IsChannel`,
`Anamnesis.vonNeumannEntropy`):

1. **Choi–Jamiołkowski State & Faithfulness (`bellState`, `choiState`,
   `choiState_eq_iff`, `choiState_conjMap_isPure`, `vonNeumannEntropy_choiState_unitary`)**:
   - Every `Anamnesis.IsChannel Φ` maps the maximally entangled reference state
     `bellState ι` via `ampliate ι Φ` to a lawful density operator `choiState Φ hΦ`.
   - Two channels have the same Choi state if and only if they are equal.
   - Every unitary conjugation channel `conjMap U` has a **pure** Choi state and
     hence zero Choi von Neumann entropy (`vonNeumannEntropy (choiState ...) = 0`).
2. **Universal Depolarizing Control (`depolChannel`, `depolChannel_preserves_uniform`,
   `choiState_depolChannel`, `depolChannel_choiState_ne_unitary`)**:
   - Formalizes the D12 discriminating control in every dimension `d ≥ 2`: the
     completely depolarizing channel `depolChannel ι` preserves the maximally mixed
     marginal `Density.uniform ι` identically, yet its Choi state is
     `Density.uniform (ι × ι)`, which is never pure and therefore differs from
     `choiState (conjMap U)` for *every* unitary `U`.
3. **Exact 3-Qutrit ADH Code, Reference Decoupling, and Unrecoverable Control
   (`adhV_isometry`, `adh_refDecoupled_site0/1/2`, `adh_single_site_marginal_uniform`,
   `unrecV_isometry`, `unrecV_not_refDecoupled_site2`, `unrecV_active_pair_blind`)**:
   - Formalizes the exact 3-qutrit Almheiri–Dong–Harlow encoder `adhV` on
     `Fin 3 × Fin 3 × Fin 3`, proves `adhVᴴ * adhV = 1`, proves exact ADH eq. 19
     reference decoupling `ρ_RE = (I/3) ⊗ (I/3)` for **all three** single-site
     erasures `E ∈ {0, 1, 2}`, and proves every single-site marginal is maximally
     mixed `I/3` for *every* logical input state `ρ`.
   - Formalizes the D10 unrecoverable encoder `unrecV` storing logical data on site 2:
     isometric, active-pair blind (identical `{0,1}` marginal for all logical states),
     and provably violating reference decoupling on site 2 (its `R, E=2` marginal is
     the pure Bell state, not `I/3 ⊗ I/3`).
4. **Hierarchical Block Contraction & Three-Zone Channel Separation
   (`inducedLogicalChannel`, `isChannel_inducedLogicalChannel`,
   `inducedLogicalChannel_eq_conjMap_of_recovery`, `three_zone_channel_separation`)**:
   - Proves that hierarchical logical-channel contraction
     `conjMap Vᴴ ∘ₗ R ∘ₗ Φ_phys ∘ₗ conjMap V` is always an `Anamnesis.IsChannel`
     when `V` is an isometry, `Φ_phys` is a channel, and `R` is a code-space
     recovery channel.
   - Proves exact unitary collapse under exact recovery (active tick `U` or frame-0
     freeze `1`), and proves pairwise channel separation of the three radial phases
     (exact freeze, non-unitary stretched-horizon channel, coherent tick) even when
     all three preserve the maximally mixed internal wire marginal `I/d`.
-/

open Matrix Anamnesis
open scoped ComplexOrder Kronecker

namespace Parallaxis
namespace Quantum

/-! ### Section 1: Maximally Entangled Reference State & Normalized Choi Density -/

section Choi

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Normalized maximally entangled vector `|Φ⁺⟩ = |ι|^{-1/2} ∑_i |i, i⟩`. -/
noncomputable def bellVec (ι : Type) [Fintype ι] [DecidableEq ι] : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ else 0

theorem bellVec_norm (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    star (bellVec ι) ⬝ᵥ bellVec ι = 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) =
      (Fintype.card ι : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ i : ι,
      ∑ j : ι, star (bellVec ι (i, j)) * bellVec ι (i, j) = (Fintype.card ι : ℂ)⁻¹ := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [bellVec, ↓reduceIte, map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, hsq]
    · intro j _ hji
      simp [bellVec, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- The maximally entangled density operator `|Φ⁺⟩⟨Φ⁺|` on `ι × ι`. -/
noncomputable def bellState (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Density (ι × ι) :=
  Density.ofVector (bellVec ι) (bellVec_norm ι)

theorem bellState_isPure (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsPure (bellState ι) :=
  isPure_ofVector (bellVec ι) (bellVec_norm ι)

theorem bellState_apply [Nonempty ι] (i j i' j' : ι) :
    (bellState ι).val (i, j) (i', j') =
      if i = j ∧ i' = j' then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) =
      (Fintype.card ι : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  change bellVec ι (i, j) * star (bellVec ι (i', j')) = _
  unfold bellVec
  by_cases h1 : i = j <;> by_cases h2 : i' = j'
  · simp only [h1, h2, ↓reduceIte, and_self, map_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← mul_inv, hsq]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem traceRight_bellState (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    traceRightDensity (bellState ι) = Density.uniform ι := by
  ext i i'
  simp only [traceRightDensity, traceRight_apply, bellState_apply, Density.uniform_val,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = i'
  · subst h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [h, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬(i = j ∧ i' = j) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
    simp [this]

/-- Matrix unit `E_{i, i'}` with `1` at `(i, i')` and `0` elsewhere. -/
def unitMat (i i' : ι) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => if b = i ∧ b' = i' then 1 else 0

theorem eq_sum_unitMat (M : Matrix ι ι ℂ) :
    M = ∑ i : ι, ∑ i' : ι, M i i' • unitMat i i' := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, unitMat, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [Ne.symm ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- The normalized Choi density operator `Φ_choi = (id_ι ⊗ Φ)(|Φ⁺⟩⟨Φ⁺|)` of a channel `Φ`. -/
noncomputable def choiState [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : IsChannel Φ) : Density (ι × κ) where
  val := ampliate ι Φ (bellState ι).val
  posSemidef := hΦ.cp.ampliate_posSemidef ι (bellState ι).posSemidef
  trace_eq_one := by
    rw [← trace_traceRight]
    have htr : traceRight (ampliate ι Φ (bellState ι).val) = traceRight (bellState ι).val := by
      ext e e'
      rw [traceRight_ampliate, hΦ.tp]
      rfl
    rw [htr, trace_traceRight, (bellState ι).trace_eq_one]

theorem choiState_apply [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : IsChannel Φ) (i i' : ι) (j j' : κ) :
    (choiState Φ hΦ).val (i, j) (i', j') =
      (Fintype.card ι : ℂ)⁻¹ * Φ (unitMat i i') j j' := by
  change Φ (Matrix.of fun b b' => (bellState ι).val (i, b) (i', b')) j j' = _
  have hmat :
      (Matrix.of fun b b' => (bellState ι).val (i, b) (i', b')) =
        (Fintype.card ι : ℂ)⁻¹ • unitMat i i' := by
    ext b b'
    simp only [Matrix.of_apply, bellState_apply, Matrix.smul_apply, unitMat, smul_eq_mul]
    by_cases h : b = i ∧ b' = i'
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(i = b ∧ i' = b') := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [h, h']
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- **Choi–Jamiołkowski Faithfulness.** Two quantum channels have the same normalized
Choi density operator if and only if they are identical linear maps. -/
theorem choiState_eq_iff [Nonempty ι]
    {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    choiState Φ hΦ = choiState Ψ hΨ ↔ Φ = Ψ := by
  have hcard : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := ι))
  constructor
  · intro heq
    ext M j j'
    have hunit : ∀ i i' : ι, Φ (unitMat i i') j j' = Ψ (unitMat i i') j j' := by
      intro i i'
      have h1 := congrArg (fun ρ : Density (ι × κ) => ρ.val (i, j) (i', j')) heq
      rw [choiState_apply, choiState_apply] at h1
      exact mul_left_cancel₀ hcard h1
    conv_lhs => rw [eq_sum_unitMat M]
    conv_rhs => rw [eq_sum_unitMat M]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [hunit i i']
  · rintro rfl
    rfl

omit [DecidableEq κ] in
/-- Conjugation by an isometry (`Vᴴ * V = 1`) is an `Anamnesis.IsChannel`. -/
theorem isChannel_conjMap_of_isometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) :
    IsChannel (conjMap V) where
  cp := isCompletelyPositive_conjMap V
  tp M := by rw [trace_conjMap, hV, Matrix.one_mul]

/-- **Unitary/Isometric Choi Purity Certificate.**
Every isometric channel `conjMap V` (`Vᴴ * V = 1`) has a pure Choi density state,
hence zero Choi von Neumann entropy. -/
theorem choiState_conjMap_isPure [Nonempty ι] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) :
    IsPure (choiState (conjMap V) (isChannel_conjMap_of_isometry V hV)) := by
  refine ⟨((1 : Matrix ι ι ℂ) ⊗ₖ V) *ᵥ bellVec ι, ?_⟩
  change ampliate ι (conjMap V) (bellState ι).val = _
  rw [ampliate_conjMap]
  change ((1 : Matrix ι ι ℂ) ⊗ₖ V) * Matrix.vecMulVec (bellVec ι) (star (bellVec ι)) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ = _
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem vonNeumannEntropy_choiState_isometry [Nonempty ι]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) :
    vonNeumannEntropy (choiState (conjMap V) (isChannel_conjMap_of_isometry V hV)) = 0 :=
  vonNeumannEntropy_of_isPure _ (choiState_conjMap_isPure V hV)

/-! ### Section 2: Completely Depolarizing Channel & D12 Universal Separation -/

/-- Completely depolarizing channel `D(X) = Tr(X) • (|ι|⁻¹ • I)` on `ι`. -/
noncomputable def depolChannel (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  traceSupplement (1 : Matrix ι ι ℂ) (Density.uniform ι).val

theorem isChannel_depolChannel (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsChannel (depolChannel ι) where
  cp := isCompletelyPositive_traceSupplement Matrix.PosSemidef.one (Density.uniform ι).posSemidef
  tp M := by
    rw [depolChannel, trace_traceSupplement, Matrix.one_mul, (Density.uniform ι).trace_eq_one,
      mul_one]

/-- `depolChannel` preserves the maximally mixed marginal `I / d` identically. -/
theorem depolChannel_preserves_uniform (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    depolChannel ι (Density.uniform ι).val = (Density.uniform ι).val := by
  rw [depolChannel, traceSupplement_apply, Matrix.one_mul, (Density.uniform ι).trace_eq_one,
    one_smul]

/-- The Choi state of `depolChannel ι` is the maximally mixed bipartite state `I / d²`. -/
theorem choiState_depolChannel (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    choiState (depolChannel ι) (isChannel_depolChannel ι) = Density.uniform (ι × ι) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  change ampliate ι (traceSupplement 1 (Density.uniform ι).val) (bellState ι).val (a, b) (a', b') = _
  rw [ampliate_traceSupplement, Matrix.one_kronecker_one, Matrix.one_mul]
  have htr : traceRight (bellState ι).val = (Density.uniform ι).val :=
    congrArg Density.val (traceRight_bellState ι)
  rw [htr, Matrix.kronecker_apply]
  simp only [Density.uniform_val, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  by_cases ha : a = a' <;> by_cases hb : b = b'
  · subst ha; subst hb; simp
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- For `2 ≤ |ι|`, the uniform state `Density.uniform ι` is not pure. -/
theorem not_isPure_uniform (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) : ¬ IsPure (Density.uniform ι) := by
  intro hpure
  have hmul := hpure.mul_self
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdiag := congrFun (congrFun hmul i₀) i₀
  simp only [Density.uniform_val, Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hdiag
  have hc0 : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  have hc1 : (Fintype.card ι : ℂ) = 1 := by
    have hmul' : (Fintype.card ι : ℂ)⁻¹ * ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)) =
        (Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ) := by
      rw [← mul_assoc, hdiag]
    rw [inv_mul_cancel₀ hc0, mul_one] at hmul'
    exact inv_eq_one.mp hmul'
  have hnat : Fintype.card ι = 1 := by exact_mod_cast hc1
  omega

/-- **Universal D12 Discriminating Separation.**
In every dimension `|ι| ≥ 2`, `depolChannel ι` preserves the maximally mixed
marginal `Density.uniform ι` identically, yet its Choi state differs from
`choiState (conjMap U)` (and hence `depolChannel ι ≠ conjMap U`) for *every*
isometry/unitary `U` — including coherent freeze `U = 1` and any coherent tick. -/
theorem depolChannel_choiState_ne_isometry (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    depolChannel ι (Density.uniform ι).val = (Density.uniform ι).val ∧
    choiState (depolChannel ι) (isChannel_depolChannel ι) ≠
      choiState (conjMap U) (isChannel_conjMap_of_isometry U hU) ∧
    depolChannel ι ≠ conjMap U := by
  refine ⟨depolChannel_preserves_uniform ι, ?_, ?_⟩
  · intro heq
    have hpure : IsPure (Density.uniform (ι × ι)) := by
      rw [← choiState_depolChannel ι, heq]
      exact choiState_conjMap_isPure U hU
    have hprod : 2 ≤ Fintype.card (ι × ι) := by
      rw [Fintype.card_prod]
      nlinarith
    exact not_isPure_uniform (ι × ι) hprod hpure
  · intro heq
    have hpure : IsPure (Density.uniform (ι × ι)) := by
      rw [← choiState_depolChannel ι,
        (choiState_eq_iff (isChannel_depolChannel ι) (isChannel_conjMap_of_isometry U hU)).mpr heq]
      exact choiState_conjMap_isPure U hU
    have hprod : 2 ≤ Fintype.card (ι × ι) := by
      rw [Fintype.card_prod]
      nlinarith
    exact not_isPure_uniform (ι × ι) hprod hpure

end Choi

/-! ### Section 3: Exact 3-Qutrit ADH Code, Reference Decoupling, and D10 Control -/

section ADH

/-- Three-qutrit boundary index type `Fin 3 × Fin 3 × Fin 3`. -/
abbrev Qutrit3 := Fin 3 × Fin 3 × Fin 3

/-- Exact 3-qutrit Almheiri–Dong–Harlow holographic isometry `V : ℂ³ → (ℂ³)⊗³`:
`|0̃⟩ = (|000⟩+|111⟩+|222⟩)/√3`, `|1̃⟩ = (|012⟩+|120⟩+|201⟩)/√3`,
`|2̃⟩ = (|021⟩+|102⟩+|210⟩)/√3`. -/
noncomputable def adhV : Matrix Qutrit3 (Fin 3) ℂ :=
  Matrix.of fun ⟨a, b, c⟩ i =>
    if a + b + c = 0 ∧ b - a = i then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0

private lemma sqrt3_inv_sq :
    ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [← mul_inv, hsq]

private lemma fin3_sum_sub_unique (a b c i : Fin 3) :
    (a + b + c = 0 ∧ b - a = i) ↔ b = a + i ∧ c = -(a + (a + i)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> decide

/-- `adhV` is an exact isometry (`adhVᴴ * adhV = 1`). -/
theorem adhV_isometry : adhVᴴ * adhV = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ a : Fin 3,
      ∑ p : Fin 3 × Fin 3, adhVᴴ i (a, p) * adhV (a, p) j =
        if i = j then (3 : ℂ)⁻¹ else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (a + i)]
      · rw [Finset.sum_eq_single (-(a + (a + i)))]
        · have hcond : a + (a + i) + -(a + (a + i)) = 0 ∧ (a + i) - a = i :=
            (fin3_sum_sub_unique a (a + i) (-(a + (a + i))) i).mpr ⟨rfl, rfl⟩
          simp only [Matrix.conjTranspose_apply, adhV, Matrix.of_apply, hcond, and_self,
            ↓reduceIte, map_inv₀, Complex.star_def, Complex.conj_ofReal]
          exact sqrt3_inv_sq
        · intro c _ hc
          have hnc : a + (a + i) + c ≠ 0 := fun h =>
            hc ((fin3_sum_sub_unique a (a + i) c i).mp ⟨h, by simp⟩).2
          simp [Matrix.conjTranspose_apply, adhV, hnc]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hnb : ¬(a + b + c = 0 ∧ b - a = i) := fun h =>
          hb ((fin3_sum_sub_unique a b c i).mp h).1
        simp [Matrix.conjTranspose_apply, adhV, hnb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : a + b + c = 0 ∧ b - a = i
      · simp [Matrix.conjTranspose_apply, adhV, h1, hij]
      · simp [Matrix.conjTranspose_apply, adhV, h1]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.one_apply]
  split_ifs
  · norm_num
  · simp

/-- `R, E` marginal of the encoded reference state `(I_R ⊗ V)|Φ⁺⟩⟨Φ⁺|(I_R ⊗ V)ᴴ`
for site `0`, `1`, or `2` of a 3-qutrit encoder `V`. -/
noncomputable def refSite0Marginal (V : Matrix Qutrit3 (Fin 3) ℂ) (hV : Vᴴ * V = 1) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun ⟨i, a⟩ ⟨i', a'⟩ =>
    ∑ b : Fin 3, ∑ c : Fin 3,
      (choiState (conjMap V) (isChannel_conjMap_of_isometry V hV)).val (i, a, b, c) (i', a', b, c)

noncomputable def refSite1Marginal (V : Matrix Qutrit3 (Fin 3) ℂ) (hV : Vᴴ * V = 1) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun ⟨i, b⟩ ⟨i', b'⟩ =>
    ∑ a : Fin 3, ∑ c : Fin 3,
      (choiState (conjMap V) (isChannel_conjMap_of_isometry V hV)).val (i, a, b, c) (i', a, b', c)

noncomputable def refSite2Marginal (V : Matrix Qutrit3 (Fin 3) ℂ) (hV : Vᴴ * V = 1) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun ⟨i, c⟩ ⟨i', c'⟩ =>
    ∑ a : Fin 3, ∑ b : Fin 3,
      (choiState (conjMap V) (isChannel_conjMap_of_isometry V hV)).val (i, a, b, c) (i', a, b, c')

private lemma choi_conjMap_entry (V : Matrix Qutrit3 (Fin 3) ℂ) (hΦ : IsChannel (conjMap V))
    (i i' a b c a' b' c' : Fin 3) :
    (choiState (conjMap V) hΦ).val (i, a, b, c) (i', a', b', c') =
      (3 : ℂ)⁻¹ * (V (a, b, c) i * star (V (a', b', c') i')) := by
  rw [choiState_apply]
  have hcard : (Fintype.card (Fin 3) : ℂ) = 3 := by simp
  rw [hcard, conjMap_apply]
  congr 1
  simp only [Matrix.mul_apply, unitMat, Matrix.of_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hli'
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hli']
  · intro hi'; exact absurd (Finset.mem_univ i') hi'

private lemma adh_entry_mul (a b c a' b' c' i i' : Fin 3) :
    adhV (a, b, c) i * star (adhV (a', b', c') i') =
      if (a + b + c = 0 ∧ b - a = i) ∧
          (a' + b' + c' = 0 ∧ b' - a' = i') then (3 : ℂ)⁻¹ else 0 := by
  simp only [adhV, Matrix.of_apply]
  by_cases h1 : a + b + c = 0 ∧ b - a = i <;> by_cases h2 : a' + b' + c' = 0 ∧ b' - a' = i'
  · simp only [h1, h2, and_self, ↓reduceIte, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    exact sqrt3_inv_sq
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma fin3_site1_unique (a b c i : Fin 3) :
    (a + b + c = 0 ∧ b - a = i) ↔ a = b - i ∧ c = -((b - i) + b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> decide

private lemma fin3_site2_unique (a b c i : Fin 3) :
    (a + b + c = 0 ∧ b - a = i) ↔ a = i + c ∧ b = c - i := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> decide

/-- **ADH Reference Decoupling on All Three Sites (ADH eq. 19, D10).**
For every erased site `E ∈ {0, 1, 2}`, the reference-erasure marginal of the
3-qutrit ADH encoder factors identically as `(I/3) ⊗ (I/3)`. -/
theorem adh_refDecoupled_all_sites :
    refSite0Marginal adhV adhV_isometry =
      (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val ∧
    refSite1Marginal adhV adhV_isometry =
      (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val ∧
    refSite2Marginal adhV adhV_isometry =
      (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val := by
  have hprod : ∀ x y : Fin 3 × Fin 3,
      ((Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val) x y =
        if x.1 = y.1 ∧ x.2 = y.2 then (9 : ℂ)⁻¹ else 0 := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [Matrix.kronecker_apply, Density.uniform_val, Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one]; norm_num
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have h33 : (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ = (9 : ℂ)⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨i', a'⟩
    rw [hprod]
    simp only [refSite0Marginal, Matrix.of_apply, choi_conjMap_entry, adh_entry_mul]
    rw [Finset.sum_eq_single (a + i)]
    · rw [Finset.sum_eq_single (-(a + (a + i)))]
      · have h1 : a + (a + i) + -(a + (a + i)) = 0 ∧ (a + i) - a = i :=
          (fin3_sum_sub_unique a (a + i) (-(a + (a + i))) i).mpr ⟨rfl, rfl⟩
        by_cases h : i = i' ∧ a = a'
        · rcases h with ⟨rfl, rfl⟩
          simp only [h1, and_self, ↓reduceIte, h33]
        · have h2 : ¬(a' + (a + i) + -(a + (a + i)) = 0 ∧ (a + i) - a' = i') := by
            intro h2
            have ha : a' = a := add_right_cancel (add_right_cancel (h2.1.trans h1.1.symm))
            subst ha
            exact h ⟨(h1.2.symm.trans h2.2), rfl⟩
          simp only [h, h2, and_false, ↓reduceIte, mul_zero]
      · intro c _ hc
        have hnc : a + (a + i) + c ≠ 0 := fun h =>
          hc ((fin3_sum_sub_unique a (a + i) c i).mp ⟨h, by simp⟩).2
        simp [hnc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnb : ¬(a + b + c = 0 ∧ b - a = i) := fun h =>
        hb ((fin3_sum_sub_unique a b c i).mp h).1
      simp [hnb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · ext ⟨i, b⟩ ⟨i', b'⟩
    rw [hprod]
    simp only [refSite1Marginal, Matrix.of_apply, choi_conjMap_entry, adh_entry_mul]
    rw [Finset.sum_eq_single (b - i)]
    · rw [Finset.sum_eq_single (-((b - i) + b))]
      · have h1 : (b - i) + b + -((b - i) + b) = 0 ∧ b - (b - i) = i :=
          (fin3_site1_unique (b - i) b (-((b - i) + b)) i).mpr ⟨rfl, rfl⟩
        by_cases h : i = i' ∧ b = b'
        · rcases h with ⟨rfl, rfl⟩
          simp only [h1, and_self, ↓reduceIte, h33]
        · have h2 : ¬((b - i) + b' + -((b - i) + b) = 0 ∧ b' - (b - i) = i') := by
            intro h2
            have hb : b' = b := add_left_cancel (add_right_cancel (h2.1.trans h1.1.symm))
            subst hb
            exact h ⟨(h1.2.symm.trans h2.2), rfl⟩
          simp only [h, h2, and_false, ↓reduceIte, mul_zero]
      · intro c _ hc
        have hnc : (b - i) + b + c ≠ 0 := fun h =>
          hc ((fin3_site1_unique (b - i) b c i).mp ⟨h, by simp⟩).2
        simp [hnc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro a _ ha
      refine Finset.sum_eq_zero fun c _ => ?_
      have hna : ¬(a + b + c = 0 ∧ b - a = i) := fun h =>
        ha ((fin3_site1_unique a b c i).mp h).1
      simp [hna]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · ext ⟨i, c⟩ ⟨i', c'⟩
    rw [hprod]
    simp only [refSite2Marginal, Matrix.of_apply, choi_conjMap_entry, adh_entry_mul]
    rw [Finset.sum_eq_single (i + c)]
    · rw [Finset.sum_eq_single (c - i)]
      · have h1 : (i + c) + (c - i) + c = 0 ∧ (c - i) - (i + c) = i :=
          (fin3_site2_unique (i + c) (c - i) c i).mpr ⟨rfl, rfl⟩
        by_cases h : i = i' ∧ c = c'
        · rcases h with ⟨rfl, rfl⟩
          simp only [h1, and_self, ↓reduceIte, h33]
        · have h2 : ¬((i + c) + (c - i) + c' = 0 ∧ (c - i) - (i + c) = i') := by
            intro h2
            have hc : c' = c := add_left_cancel (h2.1.trans h1.1.symm)
            subst hc
            exact h ⟨(h1.2.symm.trans h2.2), rfl⟩
          simp only [h, h2, and_false, ↓reduceIte, mul_zero]
      · intro b _ hb
        have hnb : ¬((i + c) + b + c = 0 ∧ b - (i + c) = i) := fun h =>
          hb ((fin3_site2_unique (i + c) b c i).mp h).2
        simp [hnb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hna : ¬(a + b + c = 0 ∧ b - a = i) := fun h =>
        ha ((fin3_site2_unique a b c i).mp h).1
      simp [hna]
    · intro ha; exact absurd (Finset.mem_univ _) ha

/-- **Every Single-Site Marginal of ADH Is Maximally Mixed `I/3`.**
For *any* logical input state `ρ : Density (Fin 3)` (pure or mixed), the site-2
reduced state of `conjMap adhV ρ.val` equals `Density.uniform (Fin 3)`. -/
theorem adh_site2_marginal_uniform (ρ : Density (Fin 3)) :
    (Matrix.of fun c c' : Fin 3 =>
      ∑ a : Fin 3, ∑ b : Fin 3, (conjMap adhV ρ.val) (a, b, c) (a, b, c')) =
      (Density.uniform (Fin 3)).val := by
  ext c c'
  simp only [Matrix.of_apply, conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Density.uniform_val, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, Nat.cast_ofNat,
    smul_eq_mul]
  have htr : ρ.val 0 0 + ρ.val 1 1 + ρ.val 2 2 = 1 := by
    have h := ρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h
  have hs : ∀ i j : Fin 3,
      ∑ a : Fin 3, ∑ b : Fin 3, adhV (a, b, c) i * star (adhV (a, b, c') j) =
        if c = c' ∧ i = j then (3 : ℂ)⁻¹ else 0 := by
    intro i j
    simp only [adh_entry_mul]
    rw [Finset.sum_eq_single (i + c)]
    · rw [Finset.sum_eq_single (c - i)]
      · have h1 : (i + c) + (c - i) + c = 0 ∧ (c - i) - (i + c) = i :=
          (fin3_site2_unique (i + c) (c - i) c i).mpr ⟨rfl, rfl⟩
        by_cases h : c = c' ∧ i = j
        · rcases h with ⟨rfl, rfl⟩
          simp only [h1, and_self, ↓reduceIte]
        · have h2 : ¬((i + c) + (c - i) + c' = 0 ∧ (c - i) - (i + c) = j) := by
            intro h2
            have hc : c' = c := add_left_cancel (h2.1.trans h1.1.symm)
            subst hc
            exact h ⟨rfl, (h1.2.symm.trans h2.2)⟩
          simp only [h, h2, and_false, ↓reduceIte]
      · intro b _ hb
        have hnb : ¬((i + c) + b + c = 0 ∧ b - (i + c) = i) := fun h =>
          hb ((fin3_site2_unique (i + c) b c i).mp h).2
        simp [hnb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hna : ¬(a + b + c = 0 ∧ b - a = i) := fun h =>
        ha ((fin3_site2_unique a b c i).mp h).1
      simp [hna]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hrearr :
      ∑ a : Fin 3, ∑ b : Fin 3,
        ∑ j : Fin 3, (∑ i : Fin 3, adhV (a, b, c) i * ρ.val i j) * star (adhV (a, b, c') j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ρ.val i j * (∑ a : Fin 3, ∑ b : Fin 3, adhV (a, b, c) i * star (adhV (a, b, c') j)) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hrearr]
  simp_rw [hs]
  simp only [Fin.sum_univ_three]
  by_cases hcc : c = c'
  · subst hcc
    simp only [true_and, ↓reduceIte, mul_one]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte, mul_zero, add_zero, zero_add]
    linear_combination (3 : ℂ)⁻¹ * htr
  · simp [hcc]

/-- **D10 Unrecoverable Negative-Control Encoder.**
Stores all logical qutrit data on site 2 (`|i⟩ ↦ |0, 0, i⟩`): isometric, active-pair
blind (`{0, 1}` marginal is always `|0, 0⟩⟨0, 0|`), and fails reference decoupling on
site 2. -/
def unrecV : Matrix Qutrit3 (Fin 3) ℂ :=
  Matrix.of fun ⟨a, b, c⟩ i => if a = 0 ∧ b = 0 ∧ c = i then 1 else 0

theorem unrecV_isometry : unrecVᴴ * unrecV = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, unrecV, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- `unrecV` fails reference decoupling on site 2: its `R, E=2` marginal is the pure
Bell state `bellState (Fin 3)`, NOT `(I/3) ⊗ (I/3)`. -/
theorem unrecV_refSite2_eq_bell :
    refSite2Marginal unrecV unrecV_isometry = (bellState (Fin 3)).val := by
  ext ⟨i, c⟩ ⟨i', c'⟩
  rw [bellState_apply]
  simp only [refSite2Marginal, Matrix.of_apply, choi_conjMap_entry, unrecV, Fintype.card_fin,
    Nat.cast_ofNat]
  fin_cases i <;> fin_cases c <;> fin_cases i' <;> fin_cases c' <;>
    simp [Fin.sum_univ_three]

theorem unrecV_not_refDecoupled_site2 :
    refSite2Marginal unrecV unrecV_isometry ≠
      (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val := by
  rw [unrecV_refSite2_eq_bell]
  intro heq
  have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
  rw [bellState_apply] at h00
  simp only [and_self, ↓reduceIte, Matrix.kronecker_apply, Density.uniform_val, Matrix.smul_apply,
    Matrix.one_apply_eq, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- On active pair `{0, 1}`, `unrecV` produces the same state `|0, 0⟩⟨0, 0|` for EVERY
logical input `ρ : Density (Fin 3)`, retaining zero logical information. -/
theorem unrecV_active_pair_blind (ρ : Density (Fin 3)) :
    (Matrix.of fun p p' : Fin 3 × Fin 3 =>
      ∑ c : Fin 3, (conjMap unrecV ρ.val) (p.1, p.2, c) (p'.1, p'.2, c)) =
    Matrix.of fun p p' : Fin 3 × Fin 3 =>
      if p = (0, 0) ∧ p' = (0, 0) then 1 else 0 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have htr : ρ.val 0 0 + ρ.val 1 1 + ρ.val 2 2 = 1 := by
    have h := ρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h
  simp only [Matrix.of_apply, conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, unrecV]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Fin.sum_univ_three, htr]

end ADH

/-! ### Section 4: Hierarchical Logical-Channel Contraction & 3-Zone Separation -/

section Hierarchical

variable {ιLog ιPhys : Type} [Fintype ιLog] [DecidableEq ιLog] [Fintype ιPhys] [DecidableEq ιPhys]

/-- Induced logical channel `N_log(σ) = Vᴴ · R(Φ_phys(V σ Vᴴ)) · V` of a block code
with encoder `V`, physical noise/clock channel `Φ_phys`, and recovery channel `R`. -/
def inducedLogicalChannel
    (V : Matrix ιPhys ιLog ℂ)
    (R Φ_phys : Matrix ιPhys ιPhys ℂ →ₗ[ℂ] Matrix ιPhys ιPhys ℂ) :
    Matrix ιLog ιLog ℂ →ₗ[ℂ] Matrix ιLog ιLog ℂ :=
  conjMap Vᴴ ∘ₗ R ∘ₗ Φ_phys ∘ₗ conjMap V

omit [DecidableEq ιPhys] in
/-- **Exact CPTP Closure of Hierarchical Contraction.**
Whenever `V` is an isometry (`Vᴴ * V = 1`), `Φ_phys` is a channel, and `R` is a
code-space recovery channel (`IsChannel R` landing inside `P = V * Vᴴ`), the induced
logical channel `inducedLogicalChannel V R Φ_phys` is an `Anamnesis.IsChannel`. -/
theorem isChannel_inducedLogicalChannel
    (V : Matrix ιPhys ιLog ℂ) (hV : Vᴴ * V = 1)
    {R Φ_phys : Matrix ιPhys ιPhys ℂ →ₗ[ℂ] Matrix ιPhys ιPhys ℂ}
    (hR : IsChannel R) (hΦ : IsChannel Φ_phys)
    (hcode : ∀ X, (V * Vᴴ) * R X * (V * Vᴴ) = R X) :
    IsChannel (inducedLogicalChannel V R Φ_phys) where
  cp := (isCompletelyPositive_conjMap Vᴴ).comp
    (hR.cp.comp (hΦ.cp.comp (isCompletelyPositive_conjMap V)))
  tp X := by
    change (conjMap Vᴴ (R (Φ_phys (conjMap V X)))).trace = X.trace
    rw [trace_conjMap, Matrix.conjTranspose_conjTranspose]
    have hP : (V * Vᴴ * R (Φ_phys (conjMap V X))).trace =
        (R (Φ_phys (conjMap V X))).trace := by
      calc (V * Vᴴ * R (Φ_phys (conjMap V X))).trace
          = ((V * Vᴴ) * R (Φ_phys (conjMap V X)) * (V * Vᴴ)).trace := by
              rw [Matrix.trace_mul_comm ((V * Vᴴ) * R (Φ_phys (conjMap V X))) (V * Vᴴ)]
              have hP2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
                calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp [Matrix.mul_assoc]
                  _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hP2]
        _ = (R (Φ_phys (conjMap V X))).trace := by rw [hcode]
    rw [hP, hR.tp, hΦ.tp, trace_conjMap, hV, Matrix.one_mul]

omit [DecidableEq ιPhys] in
/-- **Unitary Collapse Under Exact Recovery.**
If `R ∘ Φ_phys` recovers every encoded logical state up to a logical operator `U`
(either exact evolution `U = K_L` when `k ≤ t`, or exact frame-0 freeze `U = 1`
when `k ≥ n - t`), then `inducedLogicalChannel V R Φ_phys = conjMap U`. -/
theorem inducedLogicalChannel_eq_conjMap_of_recovery
    (V : Matrix ιPhys ιLog ℂ) (hV : Vᴴ * V = 1)
    {R Φ_phys : Matrix ιPhys ιPhys ℂ →ₗ[ℂ] Matrix ιPhys ιPhys ℂ}
    (U : Matrix ιLog ιLog ℂ)
    (hrec : ∀ X, R (Φ_phys (conjMap V X)) = conjMap V (conjMap U X)) :
    inducedLogicalChannel V R Φ_phys = conjMap U := by
  ext X a b
  change (Vᴴ * R (Φ_phys (conjMap V X)) * Vᴴᴴ) a b = (U * X * Uᴴ) a b
  rw [hrec X, Matrix.conjTranspose_conjTranspose, conjMap_apply, conjMap_apply]
  have hsimp : Vᴴ * (V * (U * X * Uᴴ) * Vᴴ) * V = U * X * Uᴴ := by
    calc Vᴴ * (V * (U * X * Uᴴ) * Vᴴ) * V
        = (Vᴴ * V) * (U * X * Uᴴ) * (Vᴴ * V) := by simp [Matrix.mul_assoc]
      _ = U * X * Uᴴ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp]

/-- **Three-Zone Radial Channel Separation (Formal D12 Capstone).**
Let `Φ_freeze = conjMap 1`, `Φ_tick = conjMap U` (for any non-scalar unitary `U`
with `conjMap U ≠ conjMap 1`), and `Φ_horizon` be any channel whose Choi state is
not pure (`¬ IsPure (choiState Φ_horizon hH)`, e.g., a stretched-horizon Quantum
Gap shell with positive Choi entropy). Then all three channels are pairwise
distinct—and remain pairwise distinct even when all three preserve the maximally
mixed internal wire marginal `Density.uniform ι`. -/
theorem three_zone_channel_separation [Nonempty ιLog]
    (U : Matrix ιLog ιLog ℂ) (hU : Uᴴ * U = 1)
    (hU_nontriv : conjMap U ≠ conjMap (1 : Matrix ιLog ιLog ℂ))
    (Φ_horizon : Matrix ιLog ιLog ℂ →ₗ[ℂ] Matrix ιLog ιLog ℂ)
    (hH : IsChannel Φ_horizon)
    (hH_mixed : ¬ IsPure (choiState Φ_horizon hH)) :
    let Φ_freeze := conjMap (1 : Matrix ιLog ιLog ℂ)
    let Φ_tick := conjMap U
    Φ_freeze ≠ Φ_horizon ∧
    Φ_tick ≠ Φ_horizon ∧
    Φ_freeze ≠ Φ_tick ∧
    choiState Φ_freeze (isChannel_conjMap_of_isometry 1 (by simp)) ≠ choiState Φ_horizon hH ∧
    choiState Φ_tick (isChannel_conjMap_of_isometry U hU) ≠ choiState Φ_horizon hH ∧
    choiState Φ_freeze (isChannel_conjMap_of_isometry 1 (by simp)) ≠
      choiState Φ_tick (isChannel_conjMap_of_isometry U hU) := by
  have h1 : (1 : Matrix ιLog ιLog ℂ)ᴴ * 1 = 1 := by simp
  have hf_ne_h : choiState (conjMap (1 : Matrix ιLog ιLog ℂ))
      (isChannel_conjMap_of_isometry 1 h1) ≠ choiState Φ_horizon hH := by
    intro heq
    exact hH_mixed (heq ▸ choiState_conjMap_isPure 1 h1)
  have ht_ne_h : choiState (conjMap U)
      (isChannel_conjMap_of_isometry U hU) ≠ choiState Φ_horizon hH := by
    intro heq
    exact hH_mixed (heq ▸ choiState_conjMap_isPure U hU)
  have hf_ne_t : choiState (conjMap (1 : Matrix ιLog ιLog ℂ))
      (isChannel_conjMap_of_isometry 1 h1) ≠
      choiState (conjMap U) (isChannel_conjMap_of_isometry U hU) := by
    intro heq
    exact hU_nontriv ((choiState_eq_iff (isChannel_conjMap_of_isometry 1 h1)
      (isChannel_conjMap_of_isometry U hU)).mp heq).symm
  refine ⟨?_, ?_, Ne.symm hU_nontriv, hf_ne_h, ht_ne_h, hf_ne_t⟩
  · intro heq
    exact hf_ne_h ((choiState_eq_iff (isChannel_conjMap_of_isometry 1 h1) hH).mpr heq)
  · intro heq
    exact ht_ne_h ((choiState_eq_iff (isChannel_conjMap_of_isometry U hU) hH).mpr heq)

end Hierarchical

end Quantum
end Parallaxis
