module

public import Anamnesis.Channel
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Anamnesis.Pure
public import Anamnesis.State
public import Parallaxis.QuantumGap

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
3. **Exact 3-Qutrit ADH Code, Reference Decoupling, and Transported D10 Control
   (`adhV_isometry`, `adhV_logicalX`, `adh_refDecoupled_all_sites`,
   `adh_site2_marginal_uniform`, `unrecV_isometry`, `unrecV_refSite2_eq_bell`,
   `unrecV_active_pair_blind`, `d10Transport_conj_adhFullTick`,
   `d10ControlV_isometry`, `d10ControlV_logicalX`, `d10ControlV_active_pair_blind`,
   `d10ControlV_partial_tick_active_pair_eq`,
   `d10ControlV_refSite2_eq_transported_bell`, `d10ControlV_not_refDecoupled_site2`)**:
   - Formalizes the exact 3-qutrit Almheiri–Dong–Harlow encoder `adhV` on
     `Fin 3 × Fin 3 × Fin 3` together with the production transversal physical
     tick factors `adhU0 = Z3`, `adhU1 = X3 Z3`, `adhU2 = X3² Z3`
     (`adhFullTick * adhV = adhV * qutritX`), proves `adhVᴴ * adhV = 1`, proves
     exact ADH eq. 19 reference decoupling `ρ_RE = (I/3) ⊗ (I/3)` for **all three**
     single-site erasures `E ∈ {0, 1, 2}`, and proves the site-2 marginal is
     maximally mixed `I/3` for *every* logical input state `ρ`.
   - Builds the canonical computational-basis site-2 encoder `unrecV` (`|i⟩ ↦ |0,0,i⟩`)
     and transports it by the explicit local unitary `d10Transport = I ⊗ d10W1 ⊗ d10W2`
     (which maps `(adhU0, adhU1, adhU2)` to `(Z3, Z3, X3)`) to construct the exact
     fixed-tick D10 negative control `d10ControlV`: isometric, intertwining the
     exact production ADH factors `adhFullTick * d10ControlV = d10ControlV * qutritX`,
     active-pair blind for all logical densities, matching the logical-`X` target
     on `{0, 1}` after the partial tick `adhPartialTick = adhU0 ⊗ adhU1 ⊗ I` for
     every logical density, and provably failing reference decoupling on site 2
     (its `R, E=2` marginal is the transported pure Bell state, not `I/3 ⊗ I/3`).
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

@[expose] public section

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

/-- Canonical computational-basis site-2 encoder (`|i⟩ ↦ |0, 0, i⟩`) used as the
building block for the local-unitary-transported D10 negative control `d10ControlV`.
Stores all logical qutrit data on site 2: isometric, active-pair blind (`{0, 1}`
marginal is always `|0, 0⟩⟨0, 0|`), and fails reference decoupling on site 2. -/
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

/-- Active-pair `{0, 1}` partial trace (tracing out site 2) of a 3-qutrit operator. -/
def activePairMarginal (M : Matrix Qutrit3 Qutrit3 ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p p' => ∑ c : Fin 3, M (p.1, p.2, c) (p'.1, p'.2, c)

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

/-! #### Production ADH Physical Tick & Local-Basis Transported D10 Negative Control -/

/-- Primitive cube root of unity `ω = exp(2πi / 3)`. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_ne_zero : omega3 ≠ 0 := Complex.exp_ne_zero _

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_natCast_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  rw [omega3, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have h1 : (1 : ℂ) / 3 = (n : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc ((1 : ℂ) / 3) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I / 3 := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have h3 : (3 * n : ℤ) = 1 := by
    have hc : ((3 * n : ℤ) : ℂ) = (1 : ℂ) := by
      push_cast
      rw [← h1]
      ring
    exact_mod_cast hc
  omega

private lemma omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hmul : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    calc (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 := by ring
      _ = 0 := by rw [omega3_cube, sub_self]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) omega3_ne_one
  · exact h2

private lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  have hconj : star omega3 = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    rw [omega3, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  apply mul_left_cancel₀ omega3_ne_zero
  rw [hconj, omega3, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (1 : ℂ) = omega3 ^ 3 := omega3_cube.symm
    _ = omega3 * omega3 ^ 2 := by ring

private lemma star_omega3_sq : star (omega3 ^ 2) = omega3 := by
  rw [star_pow, star_omega3]
  calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

private lemma conj_omega3 : (starRingEnd ℂ) omega3 = omega3 ^ 2 := by
  rw [← Complex.star_def, star_omega3]

private lemma omega3_pow4 : omega3 ^ 4 = omega3 := by
  calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

private lemma omega3_pow5 : omega3 ^ 5 = omega3 ^ 2 := by
  calc omega3 ^ 5 = omega3 ^ 3 * omega3 ^ 2 := by ring
    _ = omega3 ^ 2 := by rw [omega3_cube, one_mul]

private lemma omega3_pow6 : omega3 ^ 6 = 1 := by
  calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega3_cube, one_pow]

private lemma omega3_pow_fin3_sum (a b c : Fin 3) (h : a + b + c = 0) :
    omega3 ^ (a : ℕ) * (omega3 ^ (b : ℕ) * omega3 ^ (c : ℕ)) = 1 := by
  have h3 : ((a : ℕ) + (b : ℕ) + (c : ℕ)) % 3 = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hmul : omega3 ^ (a : ℕ) * (omega3 ^ (b : ℕ) * omega3 ^ (c : ℕ)) =
      omega3 ^ ((a : ℕ) + (b : ℕ) + (c : ℕ)) := by
    rw [← pow_add, ← pow_add, add_assoc]
  rw [hmul, ← Nat.div_add_mod ((a : ℕ) + (b : ℕ) + (c : ℕ)) 3, h3, add_zero, pow_mul,
    omega3_cube, one_pow]

/-- Single-qutrit Weyl shift operator `X3 |j⟩ = |(j + 1) mod 3⟩`. -/
def qutritX : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- Single-qutrit Weyl phase operator `Z3 |j⟩ = ω^j |j⟩`. -/
noncomputable def qutritZ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then omega3 ^ (i : ℕ) else 0

theorem qutritX_unitary : qutritXᴴ * qutritX = 1 ∧ qutritX * qutritXᴴ = 1 := by
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qutritX, Matrix.of_apply,
      Matrix.one_apply] <;>
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

theorem qutritZ_unitary : qutritZᴴ * qutritZ = 1 ∧ qutritZ * qutritZᴴ = 1 := by
  have hcube := omega3_cube
  have h6 := omega3_pow6
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qutritZ, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    fin_cases i <;> fin_cases j <;>
    simp [conj_omega3] <;>
    first
    | linear_combination hcube
    | linear_combination h6

/-- Production ADH physical tick factors `u0 = Z3`, `u1 = X3 Z3`, `u2 = X3² Z3`. -/
noncomputable def adhU0 : Matrix (Fin 3) (Fin 3) ℂ := qutritZ
noncomputable def adhU1 : Matrix (Fin 3) (Fin 3) ℂ := qutritX * qutritZ
noncomputable def adhU2 : Matrix (Fin 3) (Fin 3) ℂ := qutritX * qutritX * qutritZ

/-- Full-product physical tick `u0 ⊗ u1 ⊗ u2` on `Qutrit3`. -/
noncomputable def adhFullTick : Matrix Qutrit3 Qutrit3 ℂ :=
  adhU0 ⊗ₖ (adhU1 ⊗ₖ adhU2)

/-- Partial physical tick `u0 ⊗ u1 ⊗ I3` (site 2 frozen) on `Qutrit3`. -/
noncomputable def adhPartialTick : Matrix Qutrit3 Qutrit3 ℂ :=
  adhU0 ⊗ₖ (adhU1 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))

private lemma adhU1_apply (i j : Fin 3) :
    adhU1 i j = if i = j + 1 then omega3 ^ (j : ℕ) else 0 := by
  simp only [adhU1, Matrix.mul_apply, qutritX, qutritZ, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma adhU2_apply (i j : Fin 3) :
    adhU2 i j = if i = j + 2 then omega3 ^ (j : ℕ) else 0 := by
  simp only [adhU2, Matrix.mul_apply, qutritX, qutritZ, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- **Production ADH Transversal Logical-`X` Intertwining.**
The 3-qutrit ADH encoder `adhV` intertwines the fixed physical product tick
`adhFullTick = Z3 ⊗ (X3 Z3) ⊗ (X3² Z3)` with logical `qutritX`. -/
theorem adhV_logicalX : adhFullTick * adhV = adhV * qutritX := by
  ext ⟨a, b, c⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hrhs : ∑ k : Fin 3, adhV (a, b, c) k * qutritX k j = adhV (a, b, c) (j + 1) := by
    rw [Finset.sum_eq_single (j + 1)]
    · simp [qutritX]
    · intro k _ hk; simp [qutritX, hk]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  rw [hrhs]
  simp only [adhFullTick, Matrix.kronecker_apply, adhU0, qutritZ, Matrix.of_apply, adhU1_apply,
    adhU2_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (b - 1)]
    · rw [Finset.sum_eq_single (c - 2)]
      · have hb : (b - 1) + 1 = b := by simp
        have hc : (c - 2) + 2 = c := by simp
        simp only [hb, hc, ↓reduceIte]
        have hcond :
            (a + (b - 1) + (c - 2) = 0 ∧ (b - 1) - a = j) ↔
              (a + b + c = 0 ∧ b - a = j + 1) := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> decide
        simp only [adhV, Matrix.of_apply]
        by_cases h : a + (b - 1) + (c - 2) = 0 ∧ (b - 1) - a = j
        · have h' := hcond.mp h
          have hph := omega3_pow_fin3_sum a (b - 1) (c - 2) h.1
          simp only [h, h', hph, one_mul]
        · have h' : ¬(a + b + c = 0 ∧ b - a = j + 1) := fun h' => h (hcond.mpr h')
          simp only [h, h', ↓reduceIte, mul_zero]
      · intro c' _ hc'
        have hne : c ≠ c' + 2 := fun h => hc' (by subst h; simp)
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ => ?_
      have hne : b ≠ b' + 1 := fun h => hb' (by subst h; simp)
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => ?_
    simp [Ne.symm ha']
  · intro ha; exact absurd (Finset.mem_univ _) ha

/-- Local unitary on site 1 diagonalizing `adhU1 = X3 Z3` (`adhU1 * d10W1 = d10W1 * Z3`);
column 0 is the normalized `+1` eigenvector `(1, 1, ω) / √3` of `X3 Z3`. -/
noncomputable def d10W1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r k =>
    ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
      match r, k with
      | 0, _ => 1
      | 1, 0 => 1
      | 1, 1 => omega3 ^ 2
      | 1, 2 => omega3
      | 2, 0 => omega3
      | 2, 1 => omega3 ^ 2
      | 2, 2 => 1

/-- Local monomial phase-permutation unitary on site 2 conjugating `adhU2 = X3² Z3`
to `qutritX`: columns are `|0⟩`, `u2 |0⟩ = |2⟩`, `u2² |0⟩ = ω² |1⟩`. -/
noncomputable def d10W2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r k =>
    match r, k with
    | 0, 0 => 1
    | 2, 1 => 1
    | 1, 2 => omega3 ^ 2
    | _, _ => 0

/-- Local unitary basis transport `I3 ⊗ d10W1 ⊗ d10W2` on `Qutrit3`. -/
noncomputable def d10Transport : Matrix Qutrit3 Qutrit3 ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (d10W1 ⊗ₖ d10W2)

/-- **Formal D10 Unrecoverable Negative-Control Encoder.**
Transported from `unrecV` by `d10Transport = I3 ⊗ d10W1 ⊗ d10W2`, matching the
production `build_unrecoverable_adh_control` encoder: isometric, compatible with
the exact production ADH physical tick `adhFullTick = Z3 ⊗ (X3 Z3) ⊗ (X3² Z3)`
and partial tick `adhPartialTick = Z3 ⊗ (X3 Z3) ⊗ I3`, active-pair blind for all
logical inputs, and provably failing reference decoupling on site 2. -/
noncomputable def d10ControlV : Matrix Qutrit3 (Fin 3) ℂ :=
  d10Transport * unrecV

theorem d10W1_unitary : d10W1ᴴ * d10W1 = 1 ∧ d10W1 * d10W1ᴴ = 1 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (3 : ℂ)⁻¹ := sqrt3_inv_sq
  have hsum := omega3_sum
  have h3sq : 3 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = 1 := by
    rw [hsq]; norm_num
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, d10W1, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    fin_cases i <;> fin_cases j <;>
    (simp [conj_omega3]
     ring_nf
     try simp only [omega3_cube, omega3_pow4, omega3_pow5, omega3_pow6]
     first
     | linear_combination h3sq
     | linear_combination ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 * hsum)

theorem d10W2_unitary : d10W2ᴴ * d10W2 = 1 ∧ d10W2 * d10W2ᴴ = 1 := by
  have h6 := omega3_pow6
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, d10W2, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    fin_cases i <;> fin_cases j <;>
    simp [conj_omega3] <;>
    linear_combination h6

theorem d10Transport_unitary :
    d10Transportᴴ * d10Transport = 1 ∧ d10Transport * d10Transportᴴ = 1 := by
  constructor
  · simp only [d10Transport, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, d10W1_unitary.1, d10W2_unitary.1,
      Matrix.one_kronecker_one]
  · simp only [d10Transport, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, d10W1_unitary.2, d10W2_unitary.2,
      Matrix.one_kronecker_one]

theorem d10W1_intertwine_adhU1 : adhU1 * d10W1 = d10W1 * qutritZ := by
  ext i j
  simp only [Matrix.mul_apply, adhU1_apply, d10W1, qutritZ, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [omega3_cube, omega3_pow4]

theorem d10W2_intertwine_adhU2 : adhU2 * d10W2 = d10W2 * qutritX := by
  have hcube := omega3_cube
  ext i j
  simp only [Matrix.mul_apply, adhU2_apply, d10W2, qutritX, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp
  linear_combination hcube

/-- **Local-Basis Transport of the Production ADH Physical Tick.**
Conjugating the fixed production ADH tick `adhFullTick = Z3 ⊗ (X3 Z3) ⊗ (X3² Z3)`
by `d10Transport = I3 ⊗ d10W1 ⊗ d10W2` yields `Z3 ⊗ Z3 ⊗ X3` (and similarly
`adhPartialTick` transports to `Z3 ⊗ Z3 ⊗ I3`). -/
theorem d10Transport_conj_adhFullTick :
    d10Transportᴴ * adhFullTick * d10Transport = qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX) ∧
    d10Transportᴴ * adhPartialTick * d10Transport =
      qutritZ ⊗ₖ (qutritZ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hw1 : d10W1ᴴ * adhU1 * d10W1 = qutritZ := by
    rw [Matrix.mul_assoc, d10W1_intertwine_adhU1, ← Matrix.mul_assoc, d10W1_unitary.1,
      Matrix.one_mul]
  have hw2 : d10W2ᴴ * adhU2 * d10W2 = qutritX := by
    rw [Matrix.mul_assoc, d10W2_intertwine_adhU2, ← Matrix.mul_assoc, d10W2_unitary.1,
      Matrix.one_mul]
  constructor
  · simp only [d10Transport, adhFullTick, adhU0, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hw1, hw2]
  · simp only [d10Transport, adhPartialTick, adhU0, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hw1, d10W2_unitary.1]

/-- **D10 Control Isometry (`d10ControlVᴴ * d10ControlV = 1`).** -/
theorem d10ControlV_isometry : d10ControlVᴴ * d10ControlV = 1 := by
  calc d10ControlVᴴ * d10ControlV
      = unrecVᴴ * (d10Transportᴴ * d10Transport) * unrecV := by
          simp [d10ControlV, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = unrecVᴴ * unrecV := by rw [d10Transport_unitary.1, Matrix.mul_one]
    _ = 1 := unrecV_isometry

private lemma unrecV_transported_fullTick :
    (qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX)) * unrecV = unrecV * qutritX := by
  ext ⟨a, b, c⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, qutritZ, qutritX, unrecV, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp [Fin.sum_univ_three]

private lemma unrecV_transported_partialTick :
    (qutritZ ⊗ₖ (qutritZ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) * unrecV = unrecV := by
  ext ⟨a, b, c⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, qutritZ, unrecV, Matrix.of_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- **D10 Control Full-Product Logical-`X` Intertwining (D13).**
Using the exact production ADH physical tick `adhFullTick = Z3 ⊗ (X3 Z3) ⊗ (X3² Z3)`,
`adhFullTick * d10ControlV = d10ControlV * qutritX`. -/
theorem d10ControlV_logicalX : adhFullTick * d10ControlV = d10ControlV * qutritX := by
  have h1 : adhFullTick * d10Transport = d10Transport * (qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX)) := by
    calc adhFullTick * d10Transport
        = (d10Transport * d10Transportᴴ) * (adhFullTick * d10Transport) := by
            rw [d10Transport_unitary.2, Matrix.one_mul]
      _ = d10Transport * (d10Transportᴴ * adhFullTick * d10Transport) := by
            simp [Matrix.mul_assoc]
      _ = d10Transport * (qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX)) := by
            rw [d10Transport_conj_adhFullTick.1]
  calc adhFullTick * d10ControlV
      = (adhFullTick * d10Transport) * unrecV := by simp [d10ControlV, Matrix.mul_assoc]
    _ = d10Transport * ((qutritZ ⊗ₖ (qutritZ ⊗ₖ qutritX)) * unrecV) := by
          rw [h1, Matrix.mul_assoc]
    _ = d10Transport * (unrecV * qutritX) := by rw [unrecV_transported_fullTick]
    _ = d10ControlV * qutritX := by simp [d10ControlV, Matrix.mul_assoc]

private lemma d10ControlV_fixed_by_partialTick :
    adhPartialTick * d10ControlV = d10ControlV := by
  have h1 : adhPartialTick * d10Transport =
      d10Transport * (qutritZ ⊗ₖ (qutritZ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
    calc adhPartialTick * d10Transport
        = (d10Transport * d10Transportᴴ) * (adhPartialTick * d10Transport) := by
            rw [d10Transport_unitary.2, Matrix.one_mul]
      _ = d10Transport * (d10Transportᴴ * adhPartialTick * d10Transport) := by
            simp [Matrix.mul_assoc]
      _ = d10Transport * (qutritZ ⊗ₖ (qutritZ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
            rw [d10Transport_conj_adhFullTick.2]
  calc adhPartialTick * d10ControlV
      = (adhPartialTick * d10Transport) * unrecV := by simp [d10ControlV, Matrix.mul_assoc]
    _ = d10Transport * ((qutritZ ⊗ₖ (qutritZ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) * unrecV) := by
          rw [h1, Matrix.mul_assoc]
    _ = d10ControlV := by rw [unrecV_transported_partialTick]; rfl

private lemma d10ControlV_apply (a b c i : Fin 3) :
    d10ControlV (a, b, c) i = (if a = 0 then 1 else 0) * (d10W1 b 0 * d10W2 c i) := by
  rw [d10ControlV, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [d10Transport, Matrix.kronecker_apply, Matrix.one_apply, unrecV, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · rw [Finset.sum_eq_single (0 : Fin 3)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [hb']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => ?_
    simp [ha']
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **D10 Control All-Input Active-Pair Blindness (D13).**
For EVERY logical density `ρ : Density (Fin 3)`, the active-pair `{0, 1}` marginal of
`conjMap d10ControlV ρ.val` is the fixed pure product state
`conjMap (I3 ⊗ d10W1) |0, 0⟩⟨0, 0|`, independent of `ρ`. -/
theorem d10ControlV_active_pair_blind (ρ : Density (Fin 3)) :
    activePairMarginal (conjMap d10ControlV ρ.val) =
      conjMap ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ d10W1)
        (Matrix.of fun p p' : Fin 3 × Fin 3 => if p = (0, 0) ∧ p' = (0, 0) then 1 else 0) := by
  have htr : ∑ i : Fin 3, ρ.val i i = 1 := by
    simpa [Matrix.trace, Matrix.diag] using ρ.trace_eq_one
  have hW2 : ∀ i j : Fin 3,
      ∑ c : Fin 3, d10W2 c i * star (d10W2 c j) = if j = i then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun d10W2_unitary.1 j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hrhs :
      conjMap ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ d10W1)
          (Matrix.of fun p p' : Fin 3 × Fin 3 => if p = (0, 0) ∧ p' = (0, 0) then 1 else 0)
          (a, b) (a', b') =
        (if a = 0 then (1 : ℂ) else 0) * d10W1 b 0 *
          star ((if a' = 0 then (1 : ℂ) else 0) * d10W1 b' 0) := by
    simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ((0 : Fin 3), (0 : Fin 3))]
    · rw [Finset.sum_eq_single ((0 : Fin 3), (0 : Fin 3))]
      · simp [Matrix.one_apply]
      · intro p _ hp; simp [hp]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro p' _ hp'
      exact mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => by simp [hp']) _
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hrhs]
  simp only [activePairMarginal, Matrix.of_apply, conjMap_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, d10ControlV_apply]
  have hrearr :
      ∑ c : Fin 3,
        ∑ j : Fin 3,
          (∑ i : Fin 3,
              (if a = 0 then (1 : ℂ) else 0) * (d10W1 b 0 * d10W2 c i) * ρ.val i j) *
            star ((if a' = 0 then (1 : ℂ) else 0) * (d10W1 b' 0 * d10W2 c j)) =
      (if a = 0 then (1 : ℂ) else 0) * d10W1 b 0 *
        star ((if a' = 0 then (1 : ℂ) else 0) * d10W1 b' 0) *
        ∑ i : Fin 3, ∑ j : Fin 3, ρ.val i j * (∑ c : Fin 3, d10W2 c i * star (d10W2 c j)) := by
    simp only [Fin.sum_univ_three, star_mul']
    ring
  rw [hrearr]
  simp_rw [hW2]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ρ.val i j * (if j = i then (1 : ℂ) else 0)) = 1 := by
    conv_rhs => rw [← htr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [hsum, mul_one]

/-- **D10 Control Active-Pair Partial-Tick Agreement (D13).**
For EVERY logical density `ρ : Density (Fin 3)`, applying the fixed partial physical
tick `adhPartialTick = adhU0 ⊗ adhU1 ⊗ I3` (site 2 frozen) to `d10ControlV` produces
the exact same `{0, 1}` reduced density matrix as the encoded logical-`X` target
`d10ControlV * qutritX`—even though site 2 holds all logical information. -/
theorem d10ControlV_partial_tick_active_pair_eq (ρ : Density (Fin 3)) :
    activePairMarginal (conjMap (adhPartialTick * d10ControlV) ρ.val) =
      activePairMarginal (conjMap (d10ControlV * qutritX) ρ.val) := by
  let ρX : Density (Fin 3) :=
    { val := conjMap qutritX ρ.val
      posSemidef := by
        simpa [conjMap_apply] using ρ.posSemidef.mul_mul_conjTranspose_same qutritX
      trace_eq_one := by
        rw [trace_conjMap, qutritX_unitary.1, Matrix.one_mul, ρ.trace_eq_one] }
  have hrhs : conjMap (d10ControlV * qutritX) ρ.val = conjMap d10ControlV ρX.val := by
    simp [ρX, conjMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [d10ControlV_fixed_by_partialTick, hrhs, d10ControlV_active_pair_blind ρ,
    d10ControlV_active_pair_blind ρX]

private lemma conjMap_one_kronecker_d10W2_bellState (i c i' c' : Fin 3) :
    conjMap ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ d10W2) (bellState (Fin 3)).val (i, c) (i', c') =
      (3 : ℂ)⁻¹ * (d10W2 c i * star (d10W2 c' i')) := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (i', i')]
  · rw [Finset.sum_eq_single (i, i)]
    · rw [bellState_apply]
      simp only [Matrix.kronecker_apply, Matrix.one_apply, and_self, ↓reduceIte,
        Fintype.card_fin, Nat.cast_ofNat, one_mul]
      ring
    · rintro ⟨i₁, c₁⟩ _ hne
      rw [bellState_apply]
      by_cases h1 : i = i₁
      · subst h1
        have h2 : i ≠ c₁ := fun h => hne (by subst h; rfl)
        simp [h2]
      · simp [h1]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · rintro ⟨i₂, c₂⟩ _ hne
    by_cases h1 : i' = i₂
    · subst h1
      have h2 : i' ≠ c₂ := fun h => hne (by subst h; rfl)
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => ?_) _
      rcases p with ⟨i₁, c₁⟩
      rw [bellState_apply]
      simp [h2]
    · simp [Matrix.one_apply, h1]
  · intro hi'; exact absurd (Finset.mem_univ _) hi'

/-- **D10 Control Site-2 Reference Marginal Is the Transported Bell State (D13).**
Tracing out `{0, 1}` on the reference-encoded state for `d10ControlV` leaves the
pure maximally entangled state `conjMap (I3 ⊗ d10W2) (bellState (Fin 3))`. -/
theorem d10ControlV_refSite2_eq_transported_bell :
    refSite2Marginal d10ControlV d10ControlV_isometry =
      conjMap ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ d10W2) (bellState (Fin 3)).val := by
  have hW1norm : ∑ b : Fin 3, d10W1 b 0 * star (d10W1 b 0) = 1 := by
    have h := congrFun (congrFun d10W1_unitary.1 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  ext ⟨i, c⟩ ⟨i', c'⟩
  rw [conjMap_one_kronecker_d10W2_bellState]
  simp only [refSite2Marginal, Matrix.of_apply, choi_conjMap_entry, d10ControlV_apply]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · simp only [↓reduceIte, one_mul, star_mul]
    have hfactor :
        ∑ b : Fin 3, (3 : ℂ)⁻¹ * (d10W1 b 0 * d10W2 c i * (star (d10W2 c' i') * star (d10W1 b 0))) =
          (3 : ℂ)⁻¹ * (d10W2 c i * star (d10W2 c' i')) *
            ∑ b : Fin 3, d10W1 b 0 * star (d10W1 b 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfactor, hW1norm, mul_one]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **D10 Control Reference-Decoupling Failure on Site 2 (D13).**
`d10ControlV` provably violates ADH eq. 19 reference decoupling when site 2 is erased. -/
theorem d10ControlV_not_refDecoupled_site2 :
    refSite2Marginal d10ControlV d10ControlV_isometry ≠
      (Density.uniform (Fin 3)).val ⊗ₖ (Density.uniform (Fin 3)).val := by
  rw [d10ControlV_refSite2_eq_transported_bell]
  intro heq
  have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
  rw [conjMap_one_kronecker_d10W2_bellState] at h00
  simp only [d10W2, Matrix.of_apply, star_one, mul_one, Matrix.kronecker_apply,
    Density.uniform_val, Matrix.smul_apply, Matrix.one_apply_eq, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul] at h00
  norm_num at h00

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
