import Parallaxis.QuantumNoCloning

/-!
# Exact Multi-Layer Radial HaPPY Tree, 3-Channel Cone Closure, and Infinite-Depth RG Phase Diagram

This module lifts the single-block `[[5,1,3]]` HaPPY channel theorem of
`Parallaxis.QuantumNoCloning` to **arbitrary-depth multi-layer radial HaPPY trees**
and proves the exact infinite-depth renormalization-group phase diagram separating
quantum holographic clocks from classical majority clocks:

1. **5-Qubit Tensor-Channel Algebra & Exact 243-Pattern Cone Closure (`tensorChannel5`,
   `happyBulkStep`, `happyBulkStep_baseChan`, `happyBulkStep_cone_closed`)**:
   - Constructs the exact 5-qubit tensor product `tensorChannel5` of arbitrary single-qubit
     linear maps and proves its composition, 5-linearity, cyclic invariance, and `K`-twisting.
   - Proves exact 3-site logical Pauli cleaning (`happy_threeSite_logicals`) and logical
     covariance of `happyRecovery` (`happyRecovery_comm_logical`).
   - Proves **Universal Depolarizing Collapse** for all 141 patterns with `n_K ≤ 2 ∧ n_I ≤ 2`
     by a single conceptual Clifford–Pauli intertwining argument, and **Zero-Interference
     Syndrome Decoupling** for `(U_a, D_b, I, I, I)` reducing 60 two-site cases
     to the exact 16-entry bijection on `{0, 1}` and `{0, 2}`. Ten additional patterns
     with one depolarizing site and four equal unitary sites follow from single-site correction.
   - Proves that the 3-channel simplex `{a • conjMap K + b • conjMap 1 + c • D}` is
     **exactly closed** under `happyBulkStep` with universal 5-linear polynomial
     `happyPoly a := ∑_{|S| ≥ 4} ∏_{i ∈ S} a_i ∏_{j ∉ S} (1 - a_j) + (1/4) ∑_{|S| = 3} ...`.

2. **Arbitrary-Depth Radial HaPPY Trees, 125-Clock Simultaneous Three-Zone Stratification,
   Inward Migration, and D12 Wire Marginals (`happyTreeChannel`, `happyTreeChannel_exact`,
   `radial125_simultaneous_three_zones`, `radial125_horizon_migration`,
   `happyV_site_marginal_uniform`)**:
   - Proves exact closed-form radial contraction at every depth `L : ℕ`.
   - Exhibits ONE common 3-layer (125-clock) boundary tree where outer rind (`r = 2`),
     stretched horizon (`r = 1`), and deep bulk core (`r = 0`) simultaneously occupy
     exact `conjMap 1`, exact `(1/4) • conjMap K + (3/4) • D` (non-pure Choi state), and
     exact `conjMap K`, and proves exact inward horizon migration to
     `(37/64) • conjMap K + (27/64) • D` when a second outer sector freezes.
   - Proves the D12 internal-wire marginal theorem: for *every* logical density matrix `ρ`
     and every site `j : Fin 5`, the single-site reduced state of `happyV * ρ * happyVᴴ`
     is identically `Density.uniform Bool` (`I/2`).

3. **Exact Infinite-Depth Scalar RG Flow (`happyRG`, `maj5RG`, `maj5RG_sharp_cliff`,
   `happyRG_critical_point`, `happyRG_three_thermodynamic_phases`)**:
   - Proves homogeneous simplex closure and scalar iteration limits for the HaPPY
     radial RG flow `happyRG x = (5/2) x^3 - (3/2) x^5` with exact unstable critical
     point `x_* = √(2/3)`, opening a **macroscopic third depolarizing stretched-horizon
     phase** `p ∈ (1 - √(2/3), √(2/3))` of width `2√(2/3) - 1 > 3/5`, in exact contrast to
     5-clock classical majority `maj5RG x = x^3 (10 - 15 x + 6 x^2)` which has a zero-width
     sharp cliff at `p_c = 1/2`.

4. **Independent Bernoulli Boundary-Tree Bridge, Ensemble-Average Channel Limits, and
   Correlated-Law Negative Control (`bernoulliTreeWeight`, `iidHappyTreeChannel`,
   `iidHappyTreeChannel_succ`, `iidHappyTreeChannel_eq_simplexChan`,
   `iidHappyTreeChannel_three_thermodynamic_phases`, `iidHappyTreeChannel_depth1_half`,
   `iidHappyTreeChannel_endpoints`, `correlatedTree_negative_control`)**:
   - Defines the explicit finite independent Bernoulli(`p`) product law on `BoundaryTree L`
     (nonnegative weights summing to `1` for `0 ≤ p ≤ 1`, with one-leaf freeze marginal `p`
     at every leaf address `addr : Fin L → Fin 5`).
   - Defines the ensemble-averaged channel `iidHappyTreeChannel p L` directly as the finite
     weighted sum of `happyTreeChannel L T`, derives `iidHappyTreeChannel p (L + 1) =
     happyBulkStep (fun _ => iidHappyTreeChannel p L)` from product independence and channel
     multilinearity (`happyBulkStep_sum_smul`), and proves
     `iidHappyTreeChannel p L = simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)` for all `L`.
   - Transfers the scalar RG limits to **ensemble-average** channel-application and normalized
     Choi-matrix convergence in the canonical finite-dimensional product (entrywise) topology
     on `Matrix Bool Bool ℂ` and `Matrix (Bool × Bool) (Bool × Bool) ℂ` across all three open
     phases and the stationary critical boundary `p = 1 - √(2/3)`. These limits concern the
     ensemble average only; no samplewise or almost-sure assertion is claimed.
   - Certifies the depth-1 `p = 1/2` specialization `(17/64, 17/64, 30/64)` contrasted with
     individual deterministic depth-1 trees (`treeTickCoeff 1 T ∈ {0, 1/4, 1}`), the exact
     endpoints `p = 0, 1`, and a maintained globally correlated negative control
     `corrHappyTreeChannel` having identical one-leaf freeze marginals `p` yet remaining fixed
     at `simplexChan (1 - p) p` for all `L` (and failing to converge to `depolChannel Bool`
     at `p = 1/2`).
-/

namespace Parallaxis
namespace Quantum

open Anamnesis
open scoped Matrix BigOperators Kronecker

/-! ### Section 1: 5-Qubit Tensor-Channel Algebra and Exact 243-Pattern Cone Closure -/

section TensorChannel5

/-- Exact 5-qubit tensor product of five single-qubit linear maps on `Matrix Bool Bool ℂ`. -/
def tensorChannel5 (Φ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ →ₗ[ℂ] Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ where
  toFun X := Matrix.of fun x y =>
    ∑ u : Fin 5 → Bool, ∑ v : Fin 5 → Bool,
      X u v * ∏ i : Fin 5, Φ i (unitMat (u i) (v i)) (x i) (y i)
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, Finset.mul_sum]

private theorem matrix_eq_sum_unitMat (X : Matrix Bool Bool ℂ) :
    X = ∑ a : Bool, ∑ b : Bool, X a b • unitMat a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `tensorChannel5` on conjugation maps equals conjugation by the tensor product matrix. -/
theorem tensorChannel5_conjMap (M : Fin 5 → Matrix Bool Bool ℂ) :
    tensorChannel5 (fun i => conjMap (M i)) = conjMap (tensorN M) := by
  ext X x y
  simp only [tensorChannel5, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, conjMap_apply]
  have hunit : ∀ (i : Fin 5) (a b : Bool),
      (M i * unitMat a b * (M i)ᴴ) (x i) (y i) = M i (x i) a * star (M i (y i) b) := fun i a b => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitMat, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd
      have : ∑ c : Bool, M i (x i) c * (if c = a ∧ d = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [hd]
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod : ∀ u v : Fin 5 → Bool,
      (∏ i : Fin 5, (M i * unitMat (u i) (v i) * (M i)ᴴ) (x i) (y i)) =
        (∏ i : Fin 5, M i (x i) (u i)) * star (∏ i : Fin 5, M i (y i) (v i)) := fun u v => by
    simp_rw [hunit]
    rw [Finset.prod_mul_distrib, star_prod]
  simp_rw [hprod]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorN, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- `tensorChannel5` respects coordinatewise channel composition. -/
theorem tensorChannel5_comp (Φ Ψ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    tensorChannel5 (fun i => Φ i ∘ₗ Ψ i) = tensorChannel5 Φ ∘ₗ tensorChannel5 Ψ := by
  ext X x y
  simp only [tensorChannel5, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Matrix.of_apply]
  have hstep : ∀ (i : Fin 5) (a b : Bool),
      Φ i (Ψ i (unitMat a b)) (x i) (y i) =
        ∑ p : Bool × Bool, Ψ i (unitMat a b) p.1 p.2 * Φ i (unitMat p.1 p.2) (x i) (y i) := by
    intro i a b
    conv_lhs => rw [matrix_eq_sum_unitMat (Ψ i (unitMat a b))]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
  have hprod : ∀ (u v : Fin 5 → Bool),
      (∏ i : Fin 5, Φ i (Ψ i (unitMat (u i) (v i))) (x i) (y i)) =
        ∑ w : Fin 5 → Bool, ∑ z : Fin 5 → Bool,
          (∏ i : Fin 5, Ψ i (unitMat (u i) (v i)) (w i) (z i)) *
            (∏ i : Fin 5, Φ i (unitMat (w i) (z i)) (x i) (y i)) := by
    intro u v
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    let e : (Fin 5 → Bool × Bool) ≃ (Fin 5 → Bool) × (Fin 5 → Bool) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun f => ?_
    simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  simp_rw [hprod]
  trans ∑ w : Fin 5 → Bool, ∑ z : Fin 5 → Bool,
      (∑ u : Fin 5 → Bool, ∑ v : Fin 5 → Bool,
        X u v * ∏ i : Fin 5, Ψ i (unitMat (u i) (v i)) (w i) (z i)) *
        ∏ i : Fin 5, Φ i (unitMat (w i) (z i)) (x i) (y i)
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ v : Fin 5 → Bool, ∑ w : Fin 5 → Bool, ∑ z : Fin 5 → Bool, ∑ u : Fin 5 → Bool,
        X u v * ((∏ i : Fin 5, Ψ i (unitMat (u i) (v i)) (w i) (z i)) *
          ∏ i : Fin 5, Φ i (unitMat (w i) (z i)) (x i) (y i))
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  · rfl

/-- Full 5-linear expansion of `tensorChannel5` over finite weighted sums at each site. -/
theorem tensorChannel5_sum_smul {ι : Type} [Fintype ι]
    (w : Fin 5 → ι → ℂ)
    (Ψ : Fin 5 → ι → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    tensorChannel5 (fun i => ∑ k : ι, w i k • Ψ i k) =
      ∑ f : Fin 5 → ι, (∏ i : Fin 5, w i (f i)) • tensorChannel5 (fun i => Ψ i (f i)) := by
  ext X x y
  simp only [tensorChannel5, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hprod : ∀ u v : Fin 5 → Bool,
      (∏ i : Fin 5, ∑ k : ι, w i k * Ψ i k (unitMat (u i) (v i)) (x i) (y i)) =
        ∑ f : Fin 5 → ι, (∏ i : Fin 5, w i (f i)) *
          ∏ i : Fin 5, Ψ i (f i) (unitMat (u i) (v i)) (x i) (y i) := by
    intro u v
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ v : Fin 5 → Bool, ∑ f : Fin 5 → ι, ∑ u : Fin 5 → Bool,
      X u v * ((∏ i : Fin 5, w i (f i)) *
        ∏ i : Fin 5, Ψ i (f i) (unitMat (u i) (v i)) (x i) (y i))
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Exact single-layer `[[5,1,3]]` HaPPY RG step on 5 child single-qubit channels. -/
noncomputable def happyBulkStep
    (Φ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  inducedLogicalChannel happyV happyRecovery (tensorChannel5 Φ)

theorem happyBulkStep_conjMap (M : Fin 5 → Matrix Bool Bool ℂ) :
    happyBulkStep (fun i => conjMap (M i)) =
      ∑ α : Fin 16, conjMap (happyVᴴ * (happyError α)ᴴ * tensorN M * happyV) := by
  unfold happyBulkStep inducedLogicalChannel
  rw [tensorChannel5_conjMap]
  ext X a b
  have hexp : ∀ Y : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ,
      happyVᴴ * happyRecovery Y * happyV =
        ∑ α : Fin 16, (happyVᴴ * (happyError α)ᴴ) * Y * (happyVᴴ * (happyError α)ᴴ)ᴴ := by
    intro Y
    simp only [happyRecovery, LinearMap.sum_apply, conjMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold happyKraus
    calc happyVᴴ * (happyV * happyVᴴ * (happyError α)ᴴ * Y *
            (happyV * happyVᴴ * (happyError α)ᴴ)ᴴ) * happyV
        = (happyVᴴ * happyV) * happyVᴴ * (happyError α)ᴴ * Y *
            happyError α * happyV * (happyVᴴ * happyV) := by
            simp [Matrix.mul_assoc]
      _ = (happyVᴴ * (happyError α)ᴴ) * Y * (happyVᴴ * (happyError α)ᴴ)ᴴ := by
            rw [happyV_isometry, Matrix.one_mul, Matrix.mul_one]
            simp [Matrix.mul_assoc]
  simp only [LinearMap.comp_apply, conjMap_apply, LinearMap.sum_apply, Matrix.sum_apply]
  have h1 := hexp (tensorN M * (happyV * X * happyVᴴ) * (tensorN M)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose] at *
  have h1_pt := congrFun (congrFun h1 a) b
  simp only [Matrix.sum_apply] at h1_pt
  rw [h1_pt]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hmat :
      (happyVᴴ * (happyError α)ᴴ) * (tensorN M * (happyV * X * happyVᴴ) * (tensorN M)ᴴ) *
        (happyVᴴ * (happyError α)ᴴ)ᴴ =
      (happyVᴴ * (happyError α)ᴴ * tensorN M * happyV) * X *
        (happyVᴴ * (happyError α)ᴴ * tensorN M * happyV)ᴴ := by
    simp [Matrix.mul_assoc]
  rw [hmat]

theorem happyBulkStep_sum_smul {ι : Type} [Fintype ι]
    (w : Fin 5 → ι → ℂ)
    (Ψ : Fin 5 → ι → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    happyBulkStep (fun i => ∑ k : ι, w i k • Ψ i k) =
      ∑ f : Fin 5 → ι, (∏ i : Fin 5, w i (f i)) • happyBulkStep (fun i => Ψ i (f i)) := by
  unfold happyBulkStep inducedLogicalChannel
  rw [tensorChannel5_sum_smul]
  ext X a b
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]

/-- Transversal `K`-twisting of `happyBulkStep`: composing every child channel on the right
with `conjMap cliffordK` composes the induced bulk channel on the right with `conjMap cliffordK`. -/
theorem happyBulkStep_comp_K
    (Φ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    happyBulkStep (fun i => Φ i ∘ₗ conjMap cliffordK) =
      happyBulkStep Φ ∘ₗ conjMap cliffordK := by
  unfold happyBulkStep inducedLogicalChannel
  rw [tensorChannel5_comp, tensorChannel5_conjMap]
  ext X a b
  have hV : conjMap (tensorN (fun _ : Fin 5 => cliffordK)) (conjMap happyV X) =
      conjMap happyV (conjMap cliffordK X) := by
    simp only [conjMap_apply]
    calc tensorN (fun _ : Fin 5 => cliffordK) * (happyV * X * happyVᴴ) *
            (tensorN (fun _ : Fin 5 => cliffordK))ᴴ
        = (tensorN (fun _ : Fin 5 => cliffordK) * happyV) * X *
            (tensorN (fun _ : Fin 5 => cliffordK) * happyV)ᴴ := by
            simp [Matrix.mul_assoc]
      _ = (happyV * (-cliffordK)) * X * (happyV * (-cliffordK))ᴴ := by
            rw [happyV_transversal_K]
      _ = happyV * (cliffordK * X * cliffordKᴴ) * happyVᴴ := by
            simp [Matrix.mul_assoc]
  simp only [LinearMap.comp_apply, hV]

/-- Cyclic shift invariance of `happyBulkStep` on arbitrary 5-tuples of single-qubit channels. -/
theorem happyBulkStep_rot5 (k : Fin 5)
    (Φ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    happyBulkStep (fun i => Φ (i + k)) = happyBulkStep Φ := by
  let rot5 : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
    { toFun := fun x i => x (i + k)
      invFun := fun x i => x (i - k)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  let rot5ErrPerm : Fin 16 ≃ Fin 16 :=
    { toFun := fun α =>
        if α.1 = 0 then 0
        else
          let j : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
          let r : ℕ := (α.1 - 1) % 3
          ⟨1 + 3 * (j - k).1 + r, by have := (j - k).2; omega⟩
      invFun := fun α =>
        if α.1 = 0 then 0
        else
          let j : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
          let r : ℕ := (α.1 - 1) % 3
          ⟨1 + 3 * (j + k).1 + r, by have := (j + k).2; omega⟩
      left_inv := fun α => by fin_cases k <;> fin_cases α <;> decide
      right_inv := fun α => by fin_cases k <;> fin_cases α <;> decide }
  have hVrot : ∀ x c, happyV (rot5.symm x) c = happyV x c := fun x c => by
    have hsign : ∀ y : Fin 5 → Bool, happySignInt (rot5 y) = happySignInt y := fun y => by
      unfold happySignInt; fin_cases k <;> simp [rot5] <;> ring_nf
    have hwt : ∀ y : Fin 5 → Bool,
        (if rot5 y 0 then 1 else 0) + (if rot5 y 1 then 1 else 0) +
        (if rot5 y 2 then 1 else 0) + (if rot5 y 3 then 1 else 0) +
        (if rot5 y 4 then 1 else 0) =
        (if y 0 then 1 else 0) + (if y 1 then 1 else 0) + (if y 2 then 1 else 0) +
        (if y 3 then 1 else 0) + (if y 4 then 1 else 0) := fun y => by
      fin_cases k <;> simp [rot5] <;> omega
    have hVint : ∀ y b, happyVInt (rot5 y) b = happyVInt y b := fun y b => by
      have hnot : (fun i : Fin 5 => !rot5 y i) = rot5 (fun i => !y i) := rfl
      unfold happyVInt; dsimp only
      rw [hwt y, hnot, hsign y, hsign (fun i => !y i)]
    have := hVint (rot5.symm x) c
    simp only [Equiv.apply_symm_apply] at this
    simp [happyV, this]
  have hErrRot : ∀ (α : Fin 16) (i : Fin 5),
      happyErrIdx (rot5ErrPerm α) i = happyErrIdx α (i + k) := by
    have hall : ∀ (k : Fin 5) (α : Fin 16) (i : Fin 5),
        happyErrIdx (if α.1 = 0 then 0 else
          let j : Fin 5 := ⟨(α.1 - 1) / 3, by omega⟩
          let r : ℕ := (α.1 - 1) % 3
          ⟨1 + 3 * (j - k).1 + r, by have := (j - k).2; omega⟩) i = happyErrIdx α (i + k) := by
      decide
    exact fun α i => hall k α i
  have hErot : ∀ (α : Fin 16) x y,
      happyError (rot5ErrPerm α) x y = happyError α (rot5.symm x) (rot5.symm y) := by
    intro α x y
    simp only [happyError, pauli5, tensorN, Matrix.of_apply, hErrRot]
    exact Fintype.prod_equiv (Equiv.addRight k)
      (fun i => pauliMat (happyErrIdx α (i + k)) (x i) (y i))
      (fun j => pauliMat (happyErrIdx α j) (rot5.symm x j) (rot5.symm y j))
      (fun i => by simp [rot5])
  let P : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
    Matrix.of fun x y => if y = rot5.symm x then 1 else 0
  have hP_mul : ∀ A : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ, ∀ x y,
      (P * A * Pᴴ) x y = A (rot5.symm x) (rot5.symm y) := fun A x y => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (rot5.symm y)]
    · rw [Finset.sum_eq_single (rot5.symm x)]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPV : P * happyV = happyV := by
    ext x b
    rw [Matrix.mul_apply, Finset.sum_eq_single (rot5.symm x)]
    · simp only [P, Matrix.of_apply, ↓reduceIte, one_mul, hVrot]
    · intro y _ hy; simp [P, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPhV : Pᴴ * happyV = happyV := by
    ext x b
    rw [Matrix.mul_apply, Finset.sum_eq_single (rot5 x)]
    · simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, Equiv.symm_apply_apply,
        ↓reduceIte, star_one, one_mul]
      have := hVrot (rot5 x) b
      simpa using this.symm
    · intro y _ hy
      have hne : x ≠ rot5.symm y := fun h => hy (by rw [h, Equiv.apply_symm_apply])
      simp [Matrix.conjTranspose_apply, P, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_unit : Pᴴ * P = 1 := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (rot5 x)]
    · simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, Equiv.symm_apply_apply,
        ↓reduceIte, star_one, one_mul, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : y ≠ x := fun h => hxy h.symm
        simp [hxy, hne]
    · intro z _ hz
      have hne : x ≠ rot5.symm z := fun h => hz (by rw [h, Equiv.apply_symm_apply])
      simp [Matrix.conjTranspose_apply, P, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPE : ∀ α : Fin 16, P * happyError α * Pᴴ = happyError (rot5ErrPerm α) := fun α => by
    ext x y
    rw [hP_mul, hErot]
  have hP_tensor : ∀ Y : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ,
      tensorChannel5 (fun i => Φ (i + k)) (P * Y * Pᴴ) = P * tensorChannel5 Φ Y * Pᴴ := by
    intro Y
    ext x y
    rw [hP_mul]
    simp only [tensorChannel5, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hP_mul]
    refine Fintype.sum_equiv rot5.symm _ _ fun u => ?_
    refine Fintype.sum_equiv rot5.symm _ _ fun v => ?_
    congr 1
    refine Fintype.prod_equiv (Equiv.addRight k)
      (fun i => Φ (i + k) (unitMat (u i) (v i)) (x i) (y i))
      (fun j => Φ j (unitMat (rot5.symm u j) (rot5.symm v j)) (rot5.symm x j) (rot5.symm y j))
      (fun i => by simp [rot5])
  have hP_rec : ∀ Z : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ,
      happyVᴴ * happyRecovery (P * Z * Pᴴ) * happyV = happyVᴴ * happyRecovery Z * happyV := by
    intro Z
    have hV_star : happyVᴴ * P = happyVᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hPhV
    have hV_star_h : happyVᴴ * Pᴴ = happyVᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hPV
    simp only [happyRecovery, LinearMap.sum_apply, conjMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    symm
    refine Fintype.sum_equiv rot5ErrPerm _ _ fun α => ?_
    have hEh : (happyError (rot5ErrPerm α))ᴴ = P * (happyError α)ᴴ * Pᴴ := by
      rw [← hPE α]; simp [Matrix.mul_assoc]
    have hKP : happyVᴴ * happyKraus (rot5ErrPerm α) * P = happyVᴴ * happyKraus α := by
      unfold happyKraus
      rw [hEh]
      calc happyVᴴ * (happyV * happyVᴴ * (P * (happyError α)ᴴ * Pᴴ)) * P
          = (happyVᴴ * happyV) * (happyVᴴ * P) * (happyError α)ᴴ * (Pᴴ * P) := by
              simp [Matrix.mul_assoc]
        _ = happyVᴴ * (happyError α)ᴴ := by
              rw [happyV_isometry, hV_star, hP_unit, Matrix.one_mul, Matrix.mul_one]
        _ = happyVᴴ * (happyV * happyVᴴ * (happyError α)ᴴ) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, happyV_isometry, Matrix.one_mul]
    have hKPh : Pᴴ * (happyKraus (rot5ErrPerm α))ᴴ * happyV = (happyKraus α)ᴴ * happyV := by
      simpa [Matrix.mul_assoc] using congrArg Matrix.conjTranspose hKP
    calc happyVᴴ * (happyKraus α * Z * (happyKraus α)ᴴ) * happyV
        = (happyVᴴ * happyKraus α) * Z * ((happyKraus α)ᴴ * happyV) := by
            simp [Matrix.mul_assoc]
      _ = (happyVᴴ * happyKraus (rot5ErrPerm α) * P) * Z *
            (Pᴴ * (happyKraus (rot5ErrPerm α))ᴴ * happyV) := by
            rw [← hKP, ← hKPh]
      _ = happyVᴴ * (happyKraus (rot5ErrPerm α) * (P * Z * Pᴴ) *
            (happyKraus (rot5ErrPerm α))ᴴ) * happyV := by
            simp [Matrix.mul_assoc]
  ext X a b
  unfold happyBulkStep inducedLogicalChannel
  simp only [LinearMap.comp_apply, conjMap_apply, Matrix.conjTranspose_conjTranspose]
  have hVX : happyV * X * happyVᴴ = P * (happyV * X * happyVᴴ) * Pᴴ := by
    symm
    calc P * (happyV * X * happyVᴴ) * Pᴴ
        = (P * happyV) * X * (P * happyV)ᴴ := by simp [Matrix.mul_assoc]
      _ = happyV * X * happyVᴴ := by rw [hPV]
  conv_lhs => rw [hVX, hP_tensor]
  rw [hP_rec]

/-! #### 3-Site Logical Pauli Cleaning, Logical Covariance, and Universal Depolarizing Collapse -/

/-- Exact Clifford Pauli permutation `K * P_r * Kᴴ = P_{cliffordCycle r}` (`X ↦ Z ↦ Y ↦ X`). -/
def cliffordCycle : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private theorem cliffordK_mul_pauliMat (r : Fin 4) :
    cliffordK * pauliMat r = pauliMat (cliffordCycle r) * cliffordK := by
  fin_cases r <;> ext a b <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, cliffordK, cliffordKGI, pauliMat, cliffordCycle,
      pauliX, pauliY, pauliZ, giToC] <;>
    try (ring_nf; try rw [Complex.I_sq]; ring)

private theorem conjMap_cliffordK_pauliMat (r : Fin 4) :
    conjMap cliffordK ∘ₗ conjMap (pauliMat r) =
      conjMap (pauliMat (cliffordCycle r)) ∘ₗ conjMap cliffordK := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.comp_apply, conjMap_apply]
  have h1 := cliffordK_mul_pauliMat r
  have h2 : (pauliMat r)ᴴ * cliffordKᴴ = cliffordKᴴ * (pauliMat (cliffordCycle r))ᴴ := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1
  calc cliffordK * (pauliMat r * X * (pauliMat r)ᴴ) * cliffordKᴴ
      = (cliffordK * pauliMat r) * X * ((pauliMat r)ᴴ * cliffordKᴴ) := by
          simp [Matrix.mul_assoc]
    _ = (pauliMat (cliffordCycle r) * cliffordK) * X *
          (cliffordKᴴ * (pauliMat (cliffordCycle r))ᴴ) := by
          rw [h1, h2]
    _ = pauliMat (cliffordCycle r) * (cliffordK * X * cliffordKᴴ) *
          (pauliMat (cliffordCycle r))ᴴ := by
          simp [Matrix.mul_assoc]

private theorem pauliMat_herm' (r : Fin 4) : (pauliMat r)ᴴ = pauliMat r := by
  fin_cases r <;> ext a b <;> cases a <;> cases b <;> simp [pauliMat, pauliX, pauliY, pauliZ]

private theorem pauliMat_unitary' (r : Fin 4) : (pauliMat r)ᴴ * pauliMat r = 1 := by
  fin_cases r <;> ext a b <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliMat, pauliX, pauliY, pauliZ]

private theorem pauli5_herm' (p : Fin 5 → Fin 4) : (pauli5 p)ᴴ = pauli5 p := by
  unfold pauli5
  rw [tensorN_conjTranspose]
  congr 1; funext i; exact pauliMat_herm' (p i)

private theorem pauliMat_comm' (r s : Fin 4) :
    pauliMat r * pauliMat s =
      (if pauliAnticomm r s = true then (-1 : ℂ) else 1) • (pauliMat s * pauliMat r) := by
  fin_cases r <;> fin_cases s <;> ext a b <;> cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliMat, pauliX, pauliY, pauliZ, pauliAnticomm]

private theorem pauli5_comm' (p q : Fin 5 → Fin 4) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ pauli5 p * pauli5 q = s • (pauli5 q * pauli5 p) := by
  refine ⟨∏ i : Fin 5, (if pauliAnticomm (p i) (q i) = true then (-1 : ℂ) else 1), ?_, ?_⟩
  · have hpm : ∀ (S : Finset (Fin 5)),
        (∏ i ∈ S, (if pauliAnticomm (p i) (q i) = true then (-1 : ℂ) else 1)) = 1 ∨
        (∏ i ∈ S, (if pauliAnticomm (p i) (q i) = true then (-1 : ℂ) else 1)) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases ih with h | h <;> by_cases hc : pauliAnticomm (p a) (q a) = true <;>
          simp [hc, h]
    exact hpm Finset.univ
  · unfold pauli5
    rw [tensorN_mul, tensorN_mul]
    ext x y
    simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hpt : ∀ i : Fin 5,
        (pauliMat (p i) * pauliMat (q i)) (x i) (y i) =
        (if pauliAnticomm (p i) (q i) = true then (-1 : ℂ) else 1) *
          (pauliMat (q i) * pauliMat (p i)) (x i) (y i) := fun i => by
      rw [pauliMat_comm' (p i) (q i)]; simp
    simp_rw [hpt, Finset.prod_mul_distrib]

/-- Weight-3 logical Pauli operators on `{0, 1, 2}`: `X_L = Z_0 X_1 Z_2`, `Y_L = X_0 Y_1 X_2`,
`Z_L = Y_0 Z_1 Y_2` (each acting as `-P_q` on `happyV`). -/
def log012 (q : Fin 4) : Fin 5 → Fin 4 :=
  match q.1 with
  | 1 => ![3, 1, 3, 0, 0]
  | 2 => ![1, 2, 1, 0, 0]
  | 3 => ![2, 3, 2, 0, 0]
  | _ => ![0, 0, 0, 0, 0]

/-- Weight-3 logical Pauli operators on `{0, 1, 3}`: `X_L = Y_0 Y_1 X_3`, `Y_L = Z_0 Z_1 Y_3`,
`Z_L = X_0 X_1 Z_3` (each acting as `-P_q` on `happyV`). -/
def log013 (q : Fin 4) : Fin 5 → Fin 4 :=
  match q.1 with
  | 1 => ![2, 2, 0, 1, 0]
  | 2 => ![3, 3, 0, 2, 0]
  | 3 => ![1, 1, 0, 3, 0]
  | _ => ![0, 0, 0, 0, 0]

private theorem pauli5_mul_happyV_of_check (p : Fin 5 → Fin 4) (q : Fin 4)
    (hchk : ∀ k : Fin 32, ∀ b : Bool,
      let k' := pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k
      let ph := giMul (pauliPhaseGI (p 0) (k'.1 / 16 % 2 = 1))
        (giMul (pauliPhaseGI (p 1) (k'.1 / 8 % 2 = 1))
          (giMul (pauliPhaseGI (p 2) (k'.1 / 4 % 2 = 1))
            (giMul (pauliPhaseGI (p 3) (k'.1 / 2 % 2 = 1))
              (pauliPhaseGI (p 4) (k'.1 % 2 = 1)))))
      giMul ph (happyVInt32 k' b, 0) =
        giMul (-happyVInt32 k (pauliFlip q b), 0) (pauliPhaseGI q b)) :
    pauli5 p * happyV = happyV * (-pauliMat q) := by
  have hflip_invol : ∀ r : Fin 4, ∀ c : Bool, pauliFlip r (pauliFlip r c) = c := by
    intro r c; fin_cases r <;> cases c <;> decide
  have h5flip_invol : ∀ y : Fin 5 → Bool, pauli5Flip p (pauli5Flip p y) = y := fun y => by
    funext i; exact hflip_invol (p i) (y i)
  have hpauli_app : ∀ (r : Fin 4) (a b : Bool),
      pauliMat r a b = if a = pauliFlip r b then giToC (pauliPhaseGI r b) else 0 := by
    intro r a b; fin_cases r <;> cases a <;> cases b <;>
      simp [pauliMat, pauliX, pauliY, pauliZ, pauliFlip, pauliPhaseGI, giToC]
  have h5app : ∀ x y : Fin 5 → Bool,
      pauli5 p x y = if x = pauli5Flip p y then giToC (pauli5PhaseGI p y) else 0 := by
    intro x y
    simp only [pauli5, tensorN, Matrix.of_apply, hpauli_app]
    by_cases h : x = pauli5Flip p y
    · subst h
      simp only [↓reduceIte, pauli5Flip, Fin.prod_univ_five, pauli5PhaseGI]
      have hmul : ∀ a b : ℤ × ℤ, giToC (giMul a b) = giToC a * giToC b := fun a b => by
        simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
        calc ((a.1 : ℂ) * b.1 - a.2 * b.2) + ((a.1 : ℂ) * b.2 + a.2 * b.1) * Complex.I
            = (a.1 : ℂ) * b.1 + (a.1 : ℂ) * b.2 * Complex.I + a.2 * b.1 * Complex.I +
                a.2 * b.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
          _ = ((a.1 : ℂ) + a.2 * Complex.I) * ((b.1 : ℂ) + b.2 * Complex.I) := by ring
      simp only [hmul]; ring
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin 5, x i ≠ pauliFlip (p i) (y i) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hbit5_flip : ∀ k : Fin 32,
      bit5Equiv (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) = pauli5Flip p (bit5Equiv k) := by
    intro k
    have hdec : ∀ (f : Prop) [Decidable f] (b : ℕ), b ≤ 1 →
        decide ((if f then 1 - b else b) = 1) = if f then !decide (b = 1) else decide (b = 1) := by
      intro f _ b hb; by_cases hf : f
      · simp only [hf, ↓reduceIte]; interval_cases b <;> decide
      · simp [hf]
    let b0 := k.1 / 16 % 2; let b1 := k.1 / 8 % 2; let b2 := k.1 / 4 % 2
    let b3 := k.1 / 2 % 2; let b4 := k.1 % 2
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
    funext i; fin_cases i
    · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 16 % 2 = c0 := by rw [hv]; omega
      change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 4) % 2 = 1) =
        if (p 0).1 = 1 ∨ (p 0).1 = 2 then !decide ((k.1 >>> 4) % 2 = 1) else decide ((k.1 >>> 4) % 2 = 1)
      have hsh : ∀ n : ℕ, n >>> 4 = n / 16 := fun n => Nat.shiftRight_eq_div_pow n 4
      simp only [hsh, hbit]; exact hdec _ b0 (by dsimp only [b0]; omega)
    · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 8 % 2 = c1 := by rw [hv]; omega
      change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 3) % 2 = 1) =
        if (p 1).1 = 1 ∨ (p 1).1 = 2 then !decide ((k.1 >>> 3) % 2 = 1) else decide ((k.1 >>> 3) % 2 = 1)
      have hsh : ∀ n : ℕ, n >>> 3 = n / 8 := fun n => Nat.shiftRight_eq_div_pow n 3
      simp only [hsh, hbit]; exact hdec _ b1 (by dsimp only [b1]; omega)
    · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 4 % 2 = c2 := by rw [hv]; omega
      change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 2) % 2 = 1) =
        if (p 2).1 = 1 ∨ (p 2).1 = 2 then !decide ((k.1 >>> 2) % 2 = 1) else decide ((k.1 >>> 2) % 2 = 1)
      have hsh : ∀ n : ℕ, n >>> 2 = n / 4 := fun n => Nat.shiftRight_eq_div_pow n 2
      simp only [hsh, hbit]; exact hdec _ b2 (by dsimp only [b2]; omega)
    · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 2 % 2 = c3 := by rw [hv]; omega
      change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 1) % 2 = 1) =
        if (p 3).1 = 1 ∨ (p 3).1 = 2 then !decide ((k.1 >>> 1) % 2 = 1) else decide ((k.1 >>> 1) % 2 = 1)
      have hsh : ∀ n : ℕ, n >>> 1 = n / 2 := fun n => Nat.shiftRight_eq_div_pow n 1
      simp only [hsh, hbit]; exact hdec _ b3 (by dsimp only [b3]; omega)
    · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 % 2 = c4 := by rw [hv]; omega
      change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 0) % 2 = 1) =
        if (p 4).1 = 1 ∨ (p 4).1 = 2 then !decide ((k.1 >>> 0) % 2 = 1) else decide ((k.1 >>> 0) % 2 = 1)
      simp only [Nat.shiftRight_zero, hbit]; exact hdec _ b4 (by dsimp only [b4]; omega)
  have hphase_bit5 : ∀ k : Fin 32,
      pauli5PhaseGI p (bit5Equiv k) =
        giMul (pauliPhaseGI (p 0) (k.1 / 16 % 2 = 1))
          (giMul (pauliPhaseGI (p 1) (k.1 / 8 % 2 = 1))
            (giMul (pauliPhaseGI (p 2) (k.1 / 4 % 2 = 1))
              (giMul (pauliPhaseGI (p 3) (k.1 / 2 % 2 = 1))
                (pauliPhaseGI (p 4) (k.1 % 2 = 1))))) := fun k => by
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    unfold pauli5PhaseGI bit5Equiv
    simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
      Nat.shiftRight_eq_div_pow]
    norm_num
  have hVint32 : ∀ (k : Fin 32) (c : Bool), happyVInt (bit5Equiv k) c = happyVInt32 k c := by
    intro k c; fin_cases k <;> cases c <;> decide
  have hgiMulC : ∀ a b : ℤ × ℤ, giToC (giMul a b) = giToC a * giToC b := fun a b => by
    simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc ((a.1 : ℂ) * b.1 - a.2 * b.2) + ((a.1 : ℂ) * b.2 + a.2 * b.1) * Complex.I
        = (a.1 : ℂ) * b.1 + (a.1 : ℂ) * b.2 * Complex.I + a.2 * b.1 * Complex.I +
            a.2 * b.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((a.1 : ℂ) + a.2 * Complex.I) * ((b.1 : ℂ) + b.2 * Complex.I) := by ring
  ext x b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ y : Fin 5 → Bool, pauli5 p x y * happyV y b =
      giToC (pauli5PhaseGI p (pauli5Flip p x)) * happyV (pauli5Flip p x) b := by
    rw [Finset.sum_eq_single (pauli5Flip p x)]
    · rw [h5app, h5flip_invol]; simp
    · intro y _ hy
      rw [h5app]
      have hne : x ≠ pauli5Flip p y := fun h => hy (by rw [h, h5flip_invol])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR : ∑ a : Bool, happyV x a * (-pauliMat q) a b =
      happyV x (pauliFlip q b) * (-giToC (pauliPhaseGI q b)) := by
    rw [Finset.sum_eq_single (pauliFlip q b)]
    · simp [hpauli_app]
    · intro a _ ha; simp [hpauli_app, ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR]
  let k := bit5Equiv.symm x
  have hkx : x = bit5Equiv k := (Equiv.apply_symm_apply bit5Equiv x).symm
  rw [hkx, ← hbit5_flip, hphase_bit5]
  simp only [happyV, Matrix.of_apply, hVint32]
  have hc := congrArg giToC (hchk k b)
  conv_lhs at hc => rw [hgiMulC]
  conv_rhs at hc => rw [hgiMulC]
  have h0 : ∀ z : ℤ, giToC (z, 0) = (z : ℂ) := fun z => by simp [giToC]
  rw [h0, h0] at hc
  simp only [Int.cast_neg] at hc
  change giToC _ * ((1 / 4 : ℂ) * (happyVInt32 _ b : ℂ)) =
    ((1 / 4 : ℂ) * (happyVInt32 k (pauliFlip q b) : ℂ)) * (-giToC (pauliPhaseGI q b))
  calc giToC _ * ((1 / 4 : ℂ) * (happyVInt32 _ b : ℂ))
      = (1 / 4 : ℂ) * (giToC _ * (happyVInt32 _ b : ℂ)) := by ring
    _ = (1 / 4 : ℂ) * (-(happyVInt32 k (pauliFlip q b) : ℂ) * giToC (pauliPhaseGI q b)) := by
          rw [hc]
    _ = ((1 / 4 : ℂ) * (happyVInt32 k (pauliFlip q b) : ℂ)) * (-giToC (pauliPhaseGI q b)) := by
          ring

private theorem log012_action (q : Fin 4) (hq : q ≠ 0) :
    pauli5 (log012 q) * happyV = happyV * (-pauliMat q) := by
  fin_cases q
  · exact absurd rfl hq
  · exact pauli5_mul_happyV_of_check (log012 1) 1 (by decide)
  · exact pauli5_mul_happyV_of_check (log012 2) 2 (by decide)
  · exact pauli5_mul_happyV_of_check (log012 3) 3 (by decide)

private theorem log013_action (q : Fin 4) (hq : q ≠ 0) :
    pauli5 (log013 q) * happyV = happyV * (-pauliMat q) := by
  fin_cases q
  · exact absurd rfl hq
  · exact pauli5_mul_happyV_of_check (log013 1) 1 (by decide)
  · exact pauli5_mul_happyV_of_check (log013 2) 2 (by decide)
  · exact pauli5_mul_happyV_of_check (log013 3) 3 (by decide)

private theorem triple_cyclic_class (S : Finset (Fin 5)) (hS : S.card = 3) :
    ∃ k : Fin 5,
      (∀ i : Fin 5, i + k ∈ ({0, 1, 2} : Finset (Fin 5)) → i ∈ S) ∨
      (∀ i : Fin 5, i + k ∈ ({0, 1, 3} : Finset (Fin 5)) → i ∈ S) := by
  have hall : ∀ S : Finset (Fin 5), S.card = 3 →
      ∃ k : Fin 5,
        (∀ i : Fin 5, i + k ∈ ({0, 1, 2} : Finset (Fin 5)) → i ∈ S) ∨
        (∀ i : Fin 5, i + k ∈ ({0, 1, 3} : Finset (Fin 5)) → i ∈ S) := by
    decide
  exact hall S hS

/-- **Exact 3-Site Logical Pauli Cleaning for `[[5,1,3]]`.**
Every 3-qubit subset `S ⊆ Fin 5` supports exact logical Paulis `X_L, Y_L, Z_L`. -/
theorem happy_threeSite_logicals (S : Finset (Fin 5)) (hS : S.card = 3)
    (q : Fin 4) (hq : q ≠ 0) :
    ∃ p : Fin 5 → Fin 4, (∀ i : Fin 5, i ∉ S → p i = 0) ∧
      pauli5 p * happyV = happyV * (-pauliMat q) := by
  have hrot_act : ∀ (k : Fin 5) (p₀ : Fin 5 → Fin 4),
      pauli5 p₀ * happyV = happyV * (-pauliMat q) →
      pauli5 (fun i => p₀ (i + k)) * happyV = happyV * (-pauliMat q) := by
    intro k p₀ hp₀
    let rot5 : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
      { toFun := fun x i => x (i + k)
        invFun := fun x i => x (i - k)
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have hVrot : ∀ x c, happyV (rot5.symm x) c = happyV x c := fun x c => by
      have hsign : ∀ y : Fin 5 → Bool, happySignInt (rot5 y) = happySignInt y := fun y => by
        unfold happySignInt; fin_cases k <;> simp [rot5] <;> ring_nf
      have hwt : ∀ y : Fin 5 → Bool,
          (if rot5 y 0 then 1 else 0) + (if rot5 y 1 then 1 else 0) +
          (if rot5 y 2 then 1 else 0) + (if rot5 y 3 then 1 else 0) +
          (if rot5 y 4 then 1 else 0) =
          (if y 0 then 1 else 0) + (if y 1 then 1 else 0) + (if y 2 then 1 else 0) +
          (if y 3 then 1 else 0) + (if y 4 then 1 else 0) := fun y => by
        fin_cases k <;> simp [rot5] <;> omega
      have hVint : ∀ y b, happyVInt (rot5 y) b = happyVInt y b := fun y b => by
        have hnot : (fun i : Fin 5 => !rot5 y i) = rot5 (fun i => !y i) := rfl
        unfold happyVInt; dsimp only
        rw [hwt y, hnot, hsign y, hsign (fun i => !y i)]
      have := hVint (rot5.symm x) c
      simp only [Equiv.apply_symm_apply] at this
      simp [happyV, this]
    ext x b
    have hpt := congrFun (congrFun hp₀ (rot5.symm x)) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at hpt ⊢
    have hR : ∑ a : Bool, happyV (rot5.symm x) a * (-pauliMat q) a b =
        ∑ a : Bool, happyV x a * (-pauliMat q) a b :=
      Finset.sum_congr rfl fun a _ => by rw [hVrot]
    have hL : ∑ y : Fin 5 → Bool, pauli5 (fun i => p₀ (i + k)) x y * happyV y b =
        ∑ y : Fin 5 → Bool, pauli5 p₀ (rot5.symm x) y * happyV y b := by
      refine Fintype.sum_equiv rot5.symm _ _ fun y => ?_
      rw [hVrot]
      congr 1
      simp only [pauli5, tensorN, Matrix.of_apply]
      exact Fintype.prod_equiv (Equiv.addRight k)
        (fun i => pauliMat (p₀ (i + k)) (x i) (y i))
        (fun j => pauliMat (p₀ j) (rot5.symm x j) (rot5.symm y j))
        (fun i => by simp [rot5])
    rw [hL, hpt, hR]
  obtain ⟨k, hk | hk⟩ := triple_cyclic_class S hS
  · refine ⟨fun i => log012 q (i + k), ?_, hrot_act k (log012 q) (log012_action q hq)⟩
    intro i hi
    have hnot : i + k ∉ ({0, 1, 2} : Finset (Fin 5)) := fun h => hi (hk i h)
    fin_cases q
    · exact absurd rfl hq
    · have : i + k = 3 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log012, h]
    · have : i + k = 3 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log012, h]
    · have : i + k = 3 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log012, h]
  · refine ⟨fun i => log013 q (i + k), ?_, hrot_act k (log013 q) (log013_action q hq)⟩
    intro i hi
    have hnot : i + k ∉ ({0, 1, 3} : Finset (Fin 5)) := fun h => hi (hk i h)
    fin_cases q
    · exact absurd rfl hq
    · have : i + k = 2 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log013, h]
    · have : i + k = 2 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log013, h]
    · have : i + k = 2 ∨ i + k = 4 := by
        revert hnot; generalize i + k = j; fin_cases j <;> decide
      rcases this with h | h <;> simp [log013, h]

/-- `happyRecovery` commutes with conjugation by any logical Pauli string. -/
theorem happyRecovery_comm_logical (p : Fin 5 → Fin 4) (q : Fin 4)
    (hp : pauli5 p * happyV = happyV * (-pauliMat q)) :
    happyRecovery ∘ₗ conjMap (pauli5 p) = conjMap (pauli5 p) ∘ₗ happyRecovery := by
  have hPcode : pauli5 p * (happyV * happyVᴴ) = (happyV * happyVᴴ) * pauli5 p := by
    have hph : happyVᴴ * pauli5 p = (-pauliMat q) * happyVᴴ := by
      have := congrArg Matrix.conjTranspose hp
      simpa [Matrix.conjTranspose_mul, pauli5_herm', pauliMat_herm'] using this
    calc pauli5 p * (happyV * happyVᴴ)
        = (pauli5 p * happyV) * happyVᴴ := by simp [Matrix.mul_assoc]
      _ = happyV * ((-pauliMat q) * happyVᴴ) := by rw [hp]; simp [Matrix.mul_assoc]
      _ = (happyV * happyVᴴ) * pauli5 p := by rw [← hph]; simp [Matrix.mul_assoc]
  ext X a b
  simp only [LinearMap.comp_apply, happyRecovery, LinearMap.sum_apply, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  obtain ⟨s, hs, hcomm⟩ := pauli5_comm' (happyErrIdx α) p
  have hKcomm : happyKraus α * pauli5 p = s • (pauli5 p * happyKraus α) := by
    unfold happyKraus
    have hEh : (happyError α)ᴴ = happyError α := pauli5_herm' (happyErrIdx α)
    rw [hEh]
    calc happyV * happyVᴴ * happyError α * pauli5 p
        = happyV * happyVᴴ * (happyError α * pauli5 p) := by simp [Matrix.mul_assoc]
      _ = happyV * happyVᴴ * (s • (pauli5 p * happyError α)) := by
            unfold happyError; rw [hcomm]
      _ = s • ((happyV * happyVᴴ * pauli5 p) * happyError α) := by
            simp [Matrix.mul_assoc]
      _ = s • (pauli5 p * (happyV * happyVᴴ * happyError α)) := by
            rw [← hPcode]; simp [Matrix.mul_assoc]
  have hKcommH : (pauli5 p)ᴴ * (happyKraus α)ᴴ = star s • ((happyKraus α)ᴴ * (pauli5 p)ᴴ) := by
    have := congrArg Matrix.conjTranspose hKcomm
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using this
  have hs_sq : s * star s = 1 := by rcases hs with rfl | rfl <;> simp
  have hmat :
      conjMap (happyKraus α) (conjMap (pauli5 p) X) =
        conjMap (pauli5 p) (conjMap (happyKraus α) X) := by
    simp only [conjMap_apply]
    calc happyKraus α * (pauli5 p * X * (pauli5 p)ᴴ) * (happyKraus α)ᴴ
        = (happyKraus α * pauli5 p) * X * ((pauli5 p)ᴴ * (happyKraus α)ᴴ) := by
            simp [Matrix.mul_assoc]
      _ = (s • (pauli5 p * happyKraus α)) * X * (star s • ((happyKraus α)ᴴ * (pauli5 p)ᴴ)) := by
            rw [hKcomm, hKcommH]
      _ = (s * star s) • (pauli5 p * (happyKraus α * X * (happyKraus α)ᴴ) * (pauli5 p)ᴴ) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (star s) s]
      _ = pauli5 p * (happyKraus α * X * (happyKraus α)ᴴ) * (pauli5 p)ᴴ := by
            rw [hs_sq, one_smul]
  rw [hmat]

/-- Any trace-preserving linear map on `2×2` matrices whose output is invariant under
comparing `conjMap X`, `conjMap Y`, and `conjMap Z` is identically `depolChannel Bool`. -/
private theorem channel_eq_depol_of_pauli_equal
    (Φ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ)
    (htp : ∀ X, (Φ X).trace = X.trace)
    (hXZ : conjMap pauliX ∘ₗ Φ = conjMap pauliZ ∘ₗ Φ)
    (hYZ : conjMap pauliY ∘ₗ Φ = conjMap pauliZ ∘ₗ Φ) :
    Φ = depolChannel Bool := by
  ext X a b
  have h1 := congrFun (congrFun (congrArg (fun Ψ => Ψ X) hXZ) false) false
  have h2 := congrFun (congrFun (congrArg (fun Ψ => Ψ X) hXZ) false) true
  have h3 := congrFun (congrFun (congrArg (fun Ψ => Ψ X) hYZ) false) true
  simp [LinearMap.comp_apply, conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pauliX, pauliY, pauliZ] at h1 h2 h3
  have hdiag : Φ X true true = Φ X false false := by linear_combination h1
  have hoff1 : Φ X true false = -(Φ X false true) := by linear_combination h2
  have hoff2 : Φ X true false = Φ X false true := by
    have hI : Complex.I * Complex.I = (-1 : ℂ) := by rw [← sq, Complex.I_sq]
    linear_combination -h3 + Φ X true false * hI
  have hft : Φ X false true = 0 := by
    have h2z : (2 : ℂ) * Φ X false true = 0 := by linear_combination hoff1 - hoff2
    exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  have htf : Φ X true false = 0 := by rw [hoff2, hft]
  have htr : Φ X true true + Φ X false false = X.trace := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool] using htp X
  have hff : Φ X false false = X.trace / 2 := by
    have : (2 : ℂ) * Φ X false false = X.trace := by linear_combination htr - hdiag
    linear_combination this / 2
  have htt : Φ X true true = X.trace / 2 := by rw [hdiag, hff]
  simp only [depolChannel, traceSupplement_apply, Matrix.one_mul, Density.uniform_val,
    Fintype.card_bool, Nat.cast_ofNat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases a <;> cases b <;> simp [hff, htt, hft, htf, div_eq_mul_inv]

/-- Basis of the 3-channel HaPPY simplex: `0 ↦ conjMap K`, `1 ↦ conjMap 1`, `2 ↦ depolChannel`. -/
noncomputable def baseChan : Fin 3 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ
  | ⟨0, _⟩ => conjMap cliffordK
  | ⟨1, _⟩ => conjMap (1 : Matrix Bool Bool ℂ)
  | ⟨2, _⟩ => depolChannel Bool

private theorem depolChannel_comp_unitary' (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    depolChannel Bool ∘ₗ conjMap U = depolChannel Bool := by
  ext X a b
  have htr : (U * X * Uᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  simp [depolChannel, traceSupplement_apply, conjMap_apply, htr]

private theorem conjMap_comp_depolChannel' (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    conjMap U ∘ₗ depolChannel Bool = depolChannel Bool := by
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  ext X a b
  simp [depolChannel, traceSupplement_apply, conjMap_apply, Density.uniform_val, hU_right]

private theorem happyBulkStep_baseChan_tp (f : Fin 5 → Fin 3) (X : Matrix Bool Bool ℂ) :
    (happyBulkStep (fun i => baseChan (f i)) X).trace = X.trace := by
  -- Express each `baseChan (f i)` as a weighted sum over `Fin 4` of unitary `conjMap`s!
  let w : Fin 5 → Fin 4 → ℂ := fun i r =>
    if (f i).1 = 2 then (1 / 4 : ℂ) else if r.1 = 0 then 1 else 0
  let U : Fin 5 → Fin 4 → Matrix Bool Bool ℂ := fun i r =>
    if (f i).1 = 0 then cliffordK else if (f i).1 = 1 then 1 else pauliMat r
  have hbase_eq : ∀ i : Fin 5,
      baseChan (f i) = ∑ r : Fin 4, w i r • conjMap (U i r) := by
    intro i
    generalize hfi : f i = v
    fin_cases v
    · simp [baseChan, w, U, hfi]
    · simp [baseChan, w, U, hfi]
    · simp only [baseChan, w, U, hfi, Fin.sum_univ_four]
      rw [depolChannel_eq_pauli_avg]
      simp [pauliMat, smul_add]
  have hU_iso : ∀ (i : Fin 5) (r : Fin 4), (U i r)ᴴ * U i r = 1 := by
    intro i r
    dsimp only [U]
    split_ifs
    · exact cliffordK_unitary
    · simp
    · exact pauliMat_unitary' r
  have hstep : happyBulkStep (fun i => baseChan (f i)) =
      ∑ g : Fin 5 → Fin 4, (∏ i : Fin 5, w i (g i)) •
        happyBulkStep (fun i => conjMap (U i (g i))) := by
    have hfun : (fun i => baseChan (f i)) = fun i => ∑ r : Fin 4, w i r • conjMap (U i r) :=
      funext hbase_eq
    rw [hfun, happyBulkStep_sum_smul]
  rw [hstep]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  have htp_each : ∀ g : Fin 5 → Fin 4,
      (happyBulkStep (fun i => conjMap (U i (g i))) X).trace = X.trace := by
    intro g
    have hiso : (tensorN fun i => U i (g i))ᴴ * tensorN (fun i => U i (g i)) = 1 := by
      rw [tensorN_conjTranspose, tensorN_mul]
      have h1 : (fun i : Fin 5 => (U i (g i))ᴴ * U i (g i)) = fun _ => 1 :=
        funext fun i => hU_iso i (g i)
      rw [h1, tensorN_one]
    have hch : IsChannel (happyBulkStep (fun i => conjMap (U i (g i)))) := by
      unfold happyBulkStep
      rw [tensorChannel5_conjMap]
      exact isChannel_inducedLogicalChannel happyV happyV_isometry isChannel_happyRecovery
        (isChannel_conjMap_of_isometry _ hiso) happyRecovery_lands_in_code
    exact hch.tp X
  simp_rw [htp_each, ← Finset.sum_mul]
  have hsum_w : ∑ g : Fin 5 → Fin 4, ∏ i : Fin 5, w i (g i) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    generalize hfi : f i = v
    fin_cases v <;> simp [w, hfi]
  rw [hsum_w, one_mul]

/-- **Universal Depolarizing Collapse (All 141 Patterns with `n_K ≤ 2` and `n_I ≤ 2`).**
Whenever at most 2 sites apply `conjMap K` and at most 2 sites apply `conjMap 1`,
Clifford–Pauli intertwining across 3-site logical supports forces `happyBulkStep`
to collapse identically to `depolChannel Bool`. -/
theorem happyBulkStep_baseChan_depol (f : Fin 5 → Fin 3)
    (hK : (Finset.univ.filter fun i : Fin 5 => f i = 0).card ≤ 2)
    (hI : (Finset.univ.filter fun i : Fin 5 => f i = 1).card ≤ 2) :
    happyBulkStep (fun i => baseChan (f i)) = depolChannel Bool := by
  let SI := Finset.univ.filter fun i : Fin 5 => f i ≠ 0
  let SK := Finset.univ.filter fun i : Fin 5 => f i ≠ 1
  have hSI : 3 ≤ SI.card := by
    have hcomp : (Finset.univ.filter fun i : Fin 5 => f i = 0)ᶜ = SI := by
      ext i; simp [SI]
    have h := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin 5 => f i = 0)
    rw [hcomp, Fintype.card_fin] at h
    omega
  have hSK : 3 ≤ SK.card := by
    have hcomp : (Finset.univ.filter fun i : Fin 5 => f i = 1)ᶜ = SK := by
      ext i; simp [SK]
    have h := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin 5 => f i = 1)
    rw [hcomp, Fintype.card_fin] at h
    omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hSI
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hSK
  have hwrap : ∀ (p p' : Fin 5 → Fin 4) (q q' : Fin 4),
      pauli5 p * happyV = happyV * (-pauliMat q) →
      pauli5 p' * happyV = happyV * (-pauliMat q') →
      tensorChannel5 (fun i => baseChan (f i)) ∘ₗ conjMap (pauli5 p) =
        conjMap (pauli5 p') ∘ₗ tensorChannel5 (fun i => baseChan (f i)) →
      happyBulkStep (fun i => baseChan (f i)) ∘ₗ conjMap (pauliMat q) =
        conjMap (pauliMat q') ∘ₗ happyBulkStep (fun i => baseChan (f i)) := by
    intro p p' q q' hp hp' hten
    have hVp : conjMap (pauli5 p) ∘ₗ conjMap happyV = conjMap happyV ∘ₗ conjMap (pauliMat q) := by
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.comp_apply, conjMap_apply]
      calc pauli5 p * (happyV * X * happyVᴴ) * (pauli5 p)ᴴ
          = (pauli5 p * happyV) * X * (pauli5 p * happyV)ᴴ := by simp [Matrix.mul_assoc]
        _ = (happyV * (-pauliMat q)) * X * (happyV * (-pauliMat q))ᴴ := by rw [hp]
        _ = happyV * (pauliMat q * X * (pauliMat q)ᴴ) * happyVᴴ := by simp [Matrix.mul_assoc]
    have hVp' : conjMap happyVᴴ ∘ₗ conjMap (pauli5 p') = conjMap (pauliMat q') ∘ₗ conjMap happyVᴴ := by
      have hp'h : happyVᴴ * pauli5 p' = (-pauliMat q') * happyVᴴ := by
        have := congrArg Matrix.conjTranspose hp'
        simpa [Matrix.conjTranspose_mul, pauli5_herm', pauliMat_herm'] using this
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.comp_apply, conjMap_apply, Matrix.conjTranspose_conjTranspose]
      calc happyVᴴ * (pauli5 p' * X * (pauli5 p')ᴴ) * happyV
          = (happyVᴴ * pauli5 p') * X * (happyVᴴ * pauli5 p')ᴴ := by simp [Matrix.mul_assoc]
        _ = ((-pauliMat q') * happyVᴴ) * X * ((-pauliMat q') * happyVᴴ)ᴴ := by rw [hp'h]
        _ = pauliMat q' * (happyVᴴ * X * happyV) * (pauliMat q')ᴴ := by simp [Matrix.mul_assoc]
    have hrec := happyRecovery_comm_logical p' q' hp'
    unfold happyBulkStep inducedLogicalChannel
    calc (conjMap happyVᴴ ∘ₗ happyRecovery ∘ₗ tensorChannel5 (fun i => baseChan (f i)) ∘ₗ
            conjMap happyV) ∘ₗ conjMap (pauliMat q)
        = conjMap happyVᴴ ∘ₗ happyRecovery ∘ₗ tensorChannel5 (fun i => baseChan (f i)) ∘ₗ
            (conjMap happyV ∘ₗ conjMap (pauliMat q)) := by rfl
      _ = conjMap happyVᴴ ∘ₗ happyRecovery ∘ₗ
            (tensorChannel5 (fun i => baseChan (f i)) ∘ₗ conjMap (pauli5 p)) ∘ₗ
            conjMap happyV := by rw [← hVp]; rfl
      _ = conjMap happyVᴴ ∘ₗ (happyRecovery ∘ₗ conjMap (pauli5 p')) ∘ₗ
            tensorChannel5 (fun i => baseChan (f i)) ∘ₗ conjMap happyV := by rw [hten]; rfl
      _ = (conjMap happyVᴴ ∘ₗ conjMap (pauli5 p')) ∘ₗ happyRecovery ∘ₗ
            tensorChannel5 (fun i => baseChan (f i)) ∘ₗ conjMap happyV := by rw [hrec]; rfl
      _ = conjMap (pauliMat q') ∘ₗ (conjMap happyVᴴ ∘ₗ happyRecovery ∘ₗ
            tensorChannel5 (fun i => baseChan (f i)) ∘ₗ conjMap happyV) := by rw [hVp']; rfl
  have hcommI : ∀ q : Fin 4, q ≠ 0 →
      happyBulkStep (fun i => baseChan (f i)) ∘ₗ conjMap (pauliMat q) =
        conjMap (pauliMat q) ∘ₗ happyBulkStep (fun i => baseChan (f i)) := by
    intro q hq
    obtain ⟨p, hsupp, hp⟩ := happy_threeSite_logicals A hA_card q hq
    refine hwrap p p q q hp hp ?_
    rw [pauli5, ← tensorChannel5_conjMap, ← tensorChannel5_comp, ← tensorChannel5_comp]
    congr 1; funext i
    by_cases hi : i ∈ A
    · have hne0 : f i ≠ 0 := (Finset.mem_filter.mp (hA_sub hi)).2
      generalize hfi : f i = v at hne0 ⊢
      fin_cases v
      · exact absurd rfl hne0
      · ext X a b; simp [baseChan, conjMap_apply]
      · simp only [baseChan]
        rw [depolChannel_comp_unitary' _ (pauliMat_unitary' _),
          conjMap_comp_depolChannel' _ (pauliMat_unitary' _)]
    · rw [hsupp i hi]
      ext X a b; simp [pauliMat, conjMap_apply]
  have hcommK : ∀ q : Fin 4, q ≠ 0 →
      happyBulkStep (fun i => baseChan (f i)) ∘ₗ conjMap (pauliMat q) =
        conjMap (pauliMat (cliffordCycle q)) ∘ₗ happyBulkStep (fun i => baseChan (f i)) := by
    intro q hq
    obtain ⟨p, hsupp, hp⟩ := happy_threeSite_logicals B hB_card q hq
    let p' : Fin 5 → Fin 4 := fun i => cliffordCycle (p i)
    have hp' : pauli5 p' * happyV = happyV * (-pauliMat (cliffordCycle q)) := by
      have hK5 : tensorN (fun _ : Fin 5 => cliffordK) * pauli5 p =
          pauli5 p' * tensorN (fun _ : Fin 5 => cliffordK) := by
        unfold pauli5
        rw [tensorN_mul, tensorN_mul]
        congr 1; funext i
        exact cliffordK_mul_pauliMat (p i)
      have hK_right : cliffordK * cliffordKᴴ = 1 := mul_eq_one_comm.mp cliffordK_unitary
      calc pauli5 p' * happyV
          = pauli5 p' * (happyV * (-cliffordK)) * (-cliffordKᴴ) := by
              simp [Matrix.mul_assoc, hK_right]
        _ = pauli5 p' * (tensorN (fun _ : Fin 5 => cliffordK) * happyV) * (-cliffordKᴴ) := by
              rw [← happyV_transversal_K]
        _ = (pauli5 p' * tensorN (fun _ : Fin 5 => cliffordK)) * happyV * (-cliffordKᴴ) := by
              simp [Matrix.mul_assoc]
        _ = (tensorN (fun _ : Fin 5 => cliffordK) * pauli5 p) * happyV * (-cliffordKᴴ) := by
              rw [← hK5]
        _ = tensorN (fun _ : Fin 5 => cliffordK) * (pauli5 p * happyV) * (-cliffordKᴴ) := by
              simp [Matrix.mul_assoc]
        _ = (tensorN (fun _ : Fin 5 => cliffordK) * happyV) * (-pauliMat q) * (-cliffordKᴴ) := by
              rw [hp]; simp [Matrix.mul_assoc]
        _ = (happyV * (-cliffordK)) * (-pauliMat q) * (-cliffordKᴴ) := by
              rw [happyV_transversal_K]
        _ = happyV * (-(cliffordK * pauliMat q * cliffordKᴴ)) := by
              simp [Matrix.mul_assoc]
        _ = happyV * (-pauliMat (cliffordCycle q)) := by
              rw [cliffordK_mul_pauliMat q, Matrix.mul_assoc, hK_right, Matrix.mul_one]
    refine hwrap p p' q (cliffordCycle q) hp hp' ?_
    rw [pauli5, pauli5, ← tensorChannel5_conjMap, ← tensorChannel5_conjMap,
      ← tensorChannel5_comp, ← tensorChannel5_comp]
    congr 1; funext i
    by_cases hi : i ∈ B
    · have hne1 : f i ≠ 1 := (Finset.mem_filter.mp (hB_sub hi)).2
      generalize hfi : f i = v at hne1 ⊢
      fin_cases v
      · simp only [baseChan, p']; exact conjMap_cliffordK_pauliMat (p i)
      · exact absurd rfl hne1
      · simp only [baseChan, p']
        rw [depolChannel_comp_unitary' _ (pauliMat_unitary' _),
          conjMap_comp_depolChannel' _ (pauliMat_unitary' _)]
    · have h0 : p i = 0 := hsupp i hi
      have h0' : p' i = 0 := by simp [p', h0, cliffordCycle]
      rw [h0, h0']
      ext X a b; simp [pauliMat, conjMap_apply]
  refine channel_eq_depol_of_pauli_equal _ (happyBulkStep_baseChan_tp f) ?_ ?_
  · have h1 := hcommI 1 (by decide)
    have h2 := hcommK 1 (by decide)
    simpa [pauliMat, cliffordCycle] using h1.symm.trans h2
  · have h1 := hcommI 3 (by decide)
    have h2 := hcommK 3 (by decide)
    simpa [pauliMat, cliffordCycle] using h2.symm.trans h1

/-! #### Single-Depolarizing, Two-Depolarizing, and Zero-Interference Syndrome Decoupling -/

private theorem happyBulkStep_oneDepol_I (j : Fin 5) :
    happyBulkStep (fun i => if i = j then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      conjMap (1 : Matrix Bool Bool ℂ) := by
  let w : Fin 5 → Fin 4 → ℂ := fun i r =>
    if i = j then (1 / 4 : ℂ) else if r.1 = 0 then 1 else 0
  let P : Fin 5 → Fin 4 → Matrix Bool Bool ℂ := fun i r =>
    if i = j then pauliMat r else 1
  have hfun : (fun i => if i = j then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => ∑ r : Fin 4, w i r • conjMap (P i r) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [↓reduceIte, w, P, Fin.sum_univ_four]
      rw [depolChannel_eq_pauli_avg]
      simp [pauliMat, smul_add]
    · simp [hi, w, P]
  rw [hfun, happyBulkStep_sum_smul]
  have hsingle : ∀ r : Fin 4,
      happyBulkStep (fun i => conjMap (if i = j then pauliMat r else (1 : Matrix Bool Bool ℂ))) =
        conjMap (1 : Matrix Bool Bool ℂ) := by
    intro r
    rw [happyBulkStep_conjMap]
    let α₀ : Fin 16 := if r.1 = 0 then 0 else ⟨1 + 3 * j.1 + (r.1 - 1), by omega⟩
    have herr : tensorN (fun i => if i = j then pauliMat r else (1 : Matrix Bool Bool ℂ)) =
        happyError α₀ := by
      unfold happyError pauli5
      congr 1; funext i
      have hidx : happyErrIdx α₀ i = if i = j then r else 0 := by
        dsimp only [α₀]; fin_cases j <;> fin_cases r <;> fin_cases i <;> decide
      rw [hidx]; split_ifs <;> simp [pauliMat]
    rw [herr]
    have hterm : ∀ α : Fin 16,
        happyVᴴ * (happyError α)ᴴ * happyError α₀ * happyV =
          if α = α₀ then (1 : Matrix Bool Bool ℂ) else 0 := fun α => by
      simpa [Matrix.mul_assoc] using happy_knill_laflamme α α₀
    simp_rw [hterm]
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro α _ hα; simp [hα]; ext X a b; simp [conjMap_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  let gOf (r : Fin 4) : Fin 5 → Fin 4 := fun i => if i = j then r else 0
  have hzero : ∀ g : Fin 5 → Fin 4, (∃ i, i ≠ j ∧ g i ≠ 0) → (∏ i : Fin 5, w i (g i)) = 0 := by
    rintro g ⟨i₀, hi₀, hg0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [w, hi₀, hg0]
  have hfilt :
      (∑ g : Fin 5 → Fin 4, (∏ i : Fin 5, w i (g i)) • happyBulkStep (fun i => conjMap (P i (g i)))) =
      ∑ r : Fin 4, (1 / 4 : ℂ) • happyBulkStep (fun i => conjMap (P i (gOf r i))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image gOf))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, w i (gOf r i) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [w, gOf, (Finset.mem_erase.mp hi).1]
        rw [hrest, mul_one]; simp [w]
      · intro r₁ _ r₂ _ h
        have := congrFun h j
        simpa [gOf] using this
    · intro g _ hnot
      have hex : ∃ i, i ≠ j ∧ g i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hnot
        refine Finset.mem_image.mpr ⟨g j, Finset.mem_univ _, ?_⟩
        funext i; by_cases hi : i = j
        · subst hi; simp [gOf]
        · simp [gOf, hi, hall i hi]
      rw [hzero g hex, zero_smul]
  rw [hfilt]
  have hPeq : ∀ r : Fin 4,
      (fun i => conjMap (P i (gOf r i))) =
        fun i => conjMap (if i = j then pauliMat r else (1 : Matrix Bool Bool ℂ)) := by
    intro r; funext i; by_cases hi : i = j <;> simp [P, gOf, hi]
  simp_rw [hPeq, hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Explicit 16-entry syndrome/logical-Pauli/phase bijection for two-site Paulis on `{0, 1}`. -/
private def syn01 (p : Fin 16) : Fin 16 :=
  match p.1 with
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 6
  | 4 => 1 | 5 => 12 | 6 => 7 | 7 => 15
  | 8 => 2 | 9 => 13 | 10 => 10 | 11 => 8
  | 12 => 3 | 13 => 9 | 14 => 14 | _ => 11

private def cls01_p (p : Fin 16) : Fin 4 :=
  match p.1 with
  | 5 => 3 | 6 => 2 | 7 => 1
  | 9 => 2 | 10 => 1 | 11 => 3
  | 13 => 1 | 14 => 3 | 15 => 2
  | _ => 0

private def ph01_p (p : Fin 16) : ℤ × ℤ :=
  if p.1 / 4 = 0 ∨ p.1 % 4 = 0 then (1, 0) else (-1, 0)

/-- Explicit 16-entry syndrome/logical-Pauli/phase bijection for two-site Paulis on `{0, 2}`. -/
private def syn02 (p : Fin 16) : Fin 16 :=
  match p.1 with
  | 0 => 0 | 1 => 7 | 2 => 8 | 3 => 9
  | 4 => 1 | 5 => 5 | 6 => 11 | 7 => 13
  | 8 => 2 | 9 => 14 | 10 => 6 | 11 => 12
  | 12 => 3 | 13 => 10 | 14 => 15 | _ => 4

private def cls02_p (p : Fin 16) : Fin 4 :=
  match p.1 with
  | 5 => 2 | 6 => 1 | 7 => 3
  | 9 => 1 | 10 => 3 | 11 => 2
  | 13 => 3 | 14 => 2 | 15 => 1
  | _ => 0

private theorem happyV_pauli5_eval' (p : Fin 5 → Fin 4) (a b : Bool) :
    (happyVᴴ * pauli5 p * happyV) a b = (1 / 16 : ℂ) * giToC (happyPauliGI p a b) := by
  -- Use `happy_knill_laflamme`? Better: direct 25-line proof matching `QuantumNoCloning`!
  have hgiMulC : ∀ x y : ℤ × ℤ, giToC (giMul x y) = giToC x * giToC y := fun x y => by
    simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc ((x.1 : ℂ) * y.1 - x.2 * y.2) + ((x.1 : ℂ) * y.2 + x.2 * y.1) * Complex.I
        = (x.1 : ℂ) * y.1 + (x.1 : ℂ) * y.2 * Complex.I + x.2 * y.1 * Complex.I +
            x.2 * y.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((x.1 : ℂ) + x.2 * Complex.I) * ((y.1 : ℂ) + y.2 * Complex.I) := by ring
  have hgiAddC : ∀ x y : ℤ × ℤ, giToC (giAdd x y) = giToC x + giToC y := fun x y => by
    simp only [giToC, giAdd, Int.cast_add]; ring
  have hfold : ∀ (m : ℕ) (f : Fin m → ℤ × ℤ),
      giToC (Fin.foldl m (fun acc i => giAdd acc (f i)) (0, 0)) = ∑ i : Fin m, giToC (f i) := by
    intro m f
    induction m with
    | zero => simp [giToC]
    | succ m ih =>
      rw [Fin.foldl_succ_last, hgiAddC, Fin.sum_univ_castSucc, ih (fun i => f i.castSucc)]
  have hstab_fix : ∀ m : Fin 4, pauli5 (happyStabIdx m) * happyV = happyV := by
    intro m
    have hchk : ∀ m : Fin 4, ∀ k : Fin 32, ∀ c : Bool,
        let q := happyStabIdx m
        let k' := pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k
        let ph := giMul (pauliPhaseGI (q 0) (k'.1 / 16 % 2 = 1))
          (giMul (pauliPhaseGI (q 1) (k'.1 / 8 % 2 = 1))
            (giMul (pauliPhaseGI (q 2) (k'.1 / 4 % 2 = 1))
              (giMul (pauliPhaseGI (q 3) (k'.1 / 2 % 2 = 1))
                (pauliPhaseGI (q 4) (k'.1 % 2 = 1)))))
        giMul ph (happyVInt32 k' c, 0) = (happyVInt32 k c, 0) := by decide
    have h := pauli5_mul_happyV_of_check (happyStabIdx m) 0
    -- Wait: pauli5_mul_happyV_of_check has `-pauliMat 0 = -1`; instead do direct check on `happyStab_fix`!
    -- Even easier: `pauli5_mul_happyV_of_check` uses `-happyVInt32`; we only need `S * happyV = happyV`
    -- via `pauli5_comm'` + `happyStabIdx` directly!
    have hflip_invol : ∀ r : Fin 4, ∀ c : Bool, pauliFlip r (pauliFlip r c) = c := by
      intro r c; fin_cases r <;> cases c <;> decide
    have h5flip_invol : ∀ (q : Fin 5 → Fin 4) (y : Fin 5 → Bool), pauli5Flip q (pauli5Flip q y) = y :=
      fun q y => funext fun i => hflip_invol (q i) (y i)
    have hpauli_app : ∀ (r : Fin 4) (u v : Bool),
        pauliMat r u v = if u = pauliFlip r v then giToC (pauliPhaseGI r v) else 0 := by
      intro r u v; fin_cases r <;> cases u <;> cases v <;>
        simp [pauliMat, pauliX, pauliY, pauliZ, pauliFlip, pauliPhaseGI, giToC]
    have h5app : ∀ (q : Fin 5 → Fin 4) (x y : Fin 5 → Bool),
        pauli5 q x y = if x = pauli5Flip q y then giToC (pauli5PhaseGI q y) else 0 := by
      intro q x y
      simp only [pauli5, tensorN, Matrix.of_apply, hpauli_app]
      by_cases h : x = pauli5Flip q y
      · subst h; simp only [↓reduceIte, pauli5Flip, Fin.prod_univ_five, pauli5PhaseGI, hgiMulC]; ring
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin 5, x i ≠ pauliFlip (q i) (y i) := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have hVint32 : ∀ (k : Fin 32) (c : Bool), happyVInt (bit5Equiv k) c = happyVInt32 k c := by
      intro k c; fin_cases k <;> cases c <;> decide
    have hbit5_flip : ∀ (q : Fin 5 → Fin 4) (k : Fin 32),
        bit5Equiv (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k) = pauli5Flip q (bit5Equiv k) := by
      intro q k
      have hdec : ∀ (f : Prop) [Decidable f] (n : ℕ), n ≤ 1 →
          decide ((if f then 1 - n else n) = 1) = if f then !decide (n = 1) else decide (n = 1) := by
        intro f _ n hn; by_cases hf : f
        · simp only [hf, ↓reduceIte]; interval_cases n <;> decide
        · simp [hf]
      let b0 := k.1 / 16 % 2; let b1 := k.1 / 8 % 2; let b2 := k.1 / 4 % 2
      let b3 := k.1 / 2 % 2; let b4 := k.1 % 2
      let c0 := if (q 0).1 = 1 ∨ (q 0).1 = 2 then 1 - b0 else b0
      let c1 := if (q 1).1 = 1 ∨ (q 1).1 = 2 then 1 - b1 else b1
      let c2 := if (q 2).1 = 1 ∨ (q 2).1 = 2 then 1 - b2 else b2
      let c3 := if (q 3).1 = 1 ∨ (q 3).1 = 2 then 1 - b3 else b3
      let c4 := if (q 4).1 = 1 ∨ (q 4).1 = 2 then 1 - b4 else b4
      have hc0 : c0 ≤ 1 := by dsimp only [c0, b0]; split_ifs <;> omega
      have hc1 : c1 ≤ 1 := by dsimp only [c1, b1]; split_ifs <;> omega
      have hc2 : c2 ≤ 1 := by dsimp only [c2, b2]; split_ifs <;> omega
      have hc3 : c3 ≤ 1 := by dsimp only [c3, b3]; split_ifs <;> omega
      have hc4 : c4 ≤ 1 := by dsimp only [c4, b4]; split_ifs <;> omega
      have hv : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 =
          16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4 := rfl
      funext i; fin_cases i
      · have hbit : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 / 16 % 2 = c0 := by rw [hv]; omega
        change decide (((pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 >>> 4) % 2 = 1) =
          if (q 0).1 = 1 ∨ (q 0).1 = 2 then !decide ((k.1 >>> 4) % 2 = 1) else decide ((k.1 >>> 4) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 4 = n / 16 := fun n => Nat.shiftRight_eq_div_pow n 4
        simp only [hsh, hbit]; exact hdec _ b0 (by dsimp only [b0]; omega)
      · have hbit : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 / 8 % 2 = c1 := by rw [hv]; omega
        change decide (((pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 >>> 3) % 2 = 1) =
          if (q 1).1 = 1 ∨ (q 1).1 = 2 then !decide ((k.1 >>> 3) % 2 = 1) else decide ((k.1 >>> 3) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 3 = n / 8 := fun n => Nat.shiftRight_eq_div_pow n 3
        simp only [hsh, hbit]; exact hdec _ b1 (by dsimp only [b1]; omega)
      · have hbit : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 / 4 % 2 = c2 := by rw [hv]; omega
        change decide (((pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 >>> 2) % 2 = 1) =
          if (q 2).1 = 1 ∨ (q 2).1 = 2 then !decide ((k.1 >>> 2) % 2 = 1) else decide ((k.1 >>> 2) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 2 = n / 4 := fun n => Nat.shiftRight_eq_div_pow n 2
        simp only [hsh, hbit]; exact hdec _ b2 (by dsimp only [b2]; omega)
      · have hbit : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 / 2 % 2 = c3 := by rw [hv]; omega
        change decide (((pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 >>> 1) % 2 = 1) =
          if (q 3).1 = 1 ∨ (q 3).1 = 2 then !decide ((k.1 >>> 1) % 2 = 1) else decide ((k.1 >>> 1) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 1 = n / 2 := fun n => Nat.shiftRight_eq_div_pow n 1
        simp only [hsh, hbit]; exact hdec _ b3 (by dsimp only [b3]; omega)
      · have hbit : (pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 % 2 = c4 := by rw [hv]; omega
        change decide (((pauli5Flip32 (q 0) (q 1) (q 2) (q 3) (q 4) k).1 >>> 0) % 2 = 1) =
          if (q 4).1 = 1 ∨ (q 4).1 = 2 then !decide ((k.1 >>> 0) % 2 = 1) else decide ((k.1 >>> 0) % 2 = 1)
        simp only [Nat.shiftRight_zero, hbit]; exact hdec _ b4 (by dsimp only [b4]; omega)
    have hphase_bit5 : ∀ (q : Fin 5 → Fin 4) (k : Fin 32),
        pauli5PhaseGI q (bit5Equiv k) =
          giMul (pauliPhaseGI (q 0) (k.1 / 16 % 2 = 1))
            (giMul (pauliPhaseGI (q 1) (k.1 / 8 % 2 = 1))
              (giMul (pauliPhaseGI (q 2) (k.1 / 4 % 2 = 1))
                (giMul (pauliPhaseGI (q 3) (k.1 / 2 % 2 = 1))
                  (pauliPhaseGI (q 4) (k.1 % 2 = 1))))) := fun q k => by
      have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
      have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      unfold pauli5PhaseGI bit5Equiv
      simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
        Nat.shiftRight_eq_div_pow]
      norm_num
    ext x c
    rw [Matrix.mul_apply, Finset.sum_eq_single (pauli5Flip (happyStabIdx m) x)]
    · rw [h5app, h5flip_invol]; simp only [↓reduceIte]
      let k := bit5Equiv.symm x
      have hkx : x = bit5Equiv k := (Equiv.apply_symm_apply bit5Equiv x).symm
      rw [hkx, ← hbit5_flip, hphase_bit5]
      simp only [happyV, Matrix.of_apply, hVint32]
      have hc := congrArg giToC (hchk m k c)
      rw [hgiMulC] at hc
      have h0 : ∀ z : ℤ, giToC (z, 0) = (z : ℂ) := fun z => by simp [giToC]
      rw [h0, h0] at hc
      change giToC _ * ((1 / 4 : ℂ) * (happyVInt32 _ c : ℂ)) = (1 / 4 : ℂ) * (happyVInt32 k c : ℂ)
      rw [← mul_left_comm, hc]
    · intro y _ hy
      rw [h5app]
      have hne : x ≠ pauli5Flip (happyStabIdx m) y := fun h => hy (by rw [h, h5flip_invol])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  by_cases hcomm : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4) = false
  · have hex : ∃ m : Fin 4,
        pauli5Anticomm5 (p 0) (p 1) (p 2) (p 3) (p 4)
          (happyStabIdx m 0) (happyStabIdx m 1) (happyStabIdx m 2)
          (happyStabIdx m 3) (happyStabIdx m 4) = true := by
      unfold commutesWithHappyStabs5 at hcomm
      rw [Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hcomm
      rcases hcomm with ((h0 | h1) | h2) | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    obtain ⟨m, hm⟩ := hex
    let S := pauli5 (happyStabIdx m)
    have hS : S * happyV = happyV := hstab_fix m
    have hSh : Sᴴ = S := pauli5_herm' (happyStabIdx m)
    have hanti : pauli5 p * S = -(S * pauli5 p) := by
      have hxor : ∀ x y : Bool,
          (if x = true then (-1 : ℂ) else 1) * (if y = true then (-1 : ℂ) else 1) =
            if xor x y = true then (-1 : ℂ) else 1 := by
        intro x y; cases x <;> cases y <;> simp
      have hprod : pauli5 p * S =
          (if pauli5Anticomm5 (p 0) (p 1) (p 2) (p 3) (p 4)
            (happyStabIdx m 0) (happyStabIdx m 1) (happyStabIdx m 2)
            (happyStabIdx m 3) (happyStabIdx m 4) = true then (-1 : ℂ) else 1) • (S * pauli5 p) := by
        unfold S pauli5
        rw [tensorN_mul, tensorN_mul]
        ext x y
        simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have hpt : ∀ i : Fin 5,
            (pauliMat (p i) * pauliMat (happyStabIdx m i)) (x i) (y i) =
            (if pauliAnticomm (p i) (happyStabIdx m i) = true then (-1 : ℂ) else 1) *
              (pauliMat (happyStabIdx m i) * pauliMat (p i)) (x i) (y i) := fun i => by
          rw [pauliMat_comm' (p i) (happyStabIdx m i)]; simp
        simp_rw [hpt, Finset.prod_mul_distrib]
        congr 1
        simp only [Fin.prod_univ_five, pauli5Anticomm5, hxor, Bool.xor_assoc]
        exact if_congr Iff.rfl rfl rfl
      simpa [hm] using hprod
    have hneg : happyVᴴ * pauli5 p * happyV = -(happyVᴴ * pauli5 p * happyV) := by
      calc happyVᴴ * pauli5 p * happyV
          = happyVᴴ * pauli5 p * (S * happyV) := by rw [hS]
        _ = happyVᴴ * (pauli5 p * S) * happyV := by simp [Matrix.mul_assoc]
        _ = happyVᴴ * (-(S * pauli5 p)) * happyV := by rw [hanti]
        _ = -((S * happyV)ᴴ * pauli5 p * happyV) := by
              rw [Matrix.conjTranspose_mul, hSh]; simp [Matrix.mul_assoc]
        _ = -(happyVᴴ * pauli5 p * happyV) := by rw [hS]
    have hpt := congrFun (congrFun hneg a) b
    simp only [Matrix.neg_apply] at hpt
    have h2 : (2 : ℂ) * (happyVᴴ * pauli5 p * happyV) a b = 0 := by linear_combination hpt
    have hz := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hz]; simp [happyPauliGI, hcomm, giToC]
  · have hct : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4) = true := by
      cases hc : commutesWithHappyStabs5 (p 0) (p 1) (p 2) (p 3) (p 4)
      · exact absurd hc hcomm
      · rfl
    have hpauli_app : ∀ (r : Fin 4) (u v : Bool),
        pauliMat r u v = if u = pauliFlip r v then giToC (pauliPhaseGI r v) else 0 := by
      intro r u v; fin_cases r <;> cases u <;> cases v <;>
        simp [pauliMat, pauliX, pauliY, pauliZ, pauliFlip, pauliPhaseGI, giToC]
    have h5app : ∀ x y : Fin 5 → Bool,
        pauli5 p x y = if x = pauli5Flip p y then giToC (pauli5PhaseGI p y) else 0 := by
      intro x y
      simp only [pauli5, tensorN, Matrix.of_apply, hpauli_app]
      by_cases h : x = pauli5Flip p y
      · subst h; simp only [↓reduceIte, pauli5Flip, Fin.prod_univ_five, pauli5PhaseGI, hgiMulC]; ring
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin 5, x i ≠ pauliFlip (p i) (y i) := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have hVint32 : ∀ (k : Fin 32) (c : Bool), happyVInt (bit5Equiv k) c = happyVInt32 k c := by
      intro k c; fin_cases k <;> cases c <;> decide
    have hbit5_flip : ∀ k : Fin 32,
        bit5Equiv (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) = pauli5Flip p (bit5Equiv k) := by
      intro k
      have hdec : ∀ (f : Prop) [Decidable f] (n : ℕ), n ≤ 1 →
          decide ((if f then 1 - n else n) = 1) = if f then !decide (n = 1) else decide (n = 1) := by
        intro f _ n hn; by_cases hf : f
        · simp only [hf, ↓reduceIte]; interval_cases n <;> decide
        · simp [hf]
      let b0 := k.1 / 16 % 2; let b1 := k.1 / 8 % 2; let b2 := k.1 / 4 % 2
      let b3 := k.1 / 2 % 2; let b4 := k.1 % 2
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
      funext i; fin_cases i
      · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 16 % 2 = c0 := by rw [hv]; omega
        change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 4) % 2 = 1) =
          if (p 0).1 = 1 ∨ (p 0).1 = 2 then !decide ((k.1 >>> 4) % 2 = 1) else decide ((k.1 >>> 4) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 4 = n / 16 := fun n => Nat.shiftRight_eq_div_pow n 4
        simp only [hsh, hbit]; exact hdec _ b0 (by dsimp only [b0]; omega)
      · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 8 % 2 = c1 := by rw [hv]; omega
        change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 3) % 2 = 1) =
          if (p 1).1 = 1 ∨ (p 1).1 = 2 then !decide ((k.1 >>> 3) % 2 = 1) else decide ((k.1 >>> 3) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 3 = n / 8 := fun n => Nat.shiftRight_eq_div_pow n 3
        simp only [hsh, hbit]; exact hdec _ b1 (by dsimp only [b1]; omega)
      · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 4 % 2 = c2 := by rw [hv]; omega
        change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 2) % 2 = 1) =
          if (p 2).1 = 1 ∨ (p 2).1 = 2 then !decide ((k.1 >>> 2) % 2 = 1) else decide ((k.1 >>> 2) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 2 = n / 4 := fun n => Nat.shiftRight_eq_div_pow n 2
        simp only [hsh, hbit]; exact hdec _ b2 (by dsimp only [b2]; omega)
      · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 / 2 % 2 = c3 := by rw [hv]; omega
        change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 1) % 2 = 1) =
          if (p 3).1 = 1 ∨ (p 3).1 = 2 then !decide ((k.1 >>> 1) % 2 = 1) else decide ((k.1 >>> 1) % 2 = 1)
        have hsh : ∀ n : ℕ, n >>> 1 = n / 2 := fun n => Nat.shiftRight_eq_div_pow n 1
        simp only [hsh, hbit]; exact hdec _ b3 (by dsimp only [b3]; omega)
      · have hbit : (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 % 2 = c4 := by rw [hv]; omega
        change decide (((pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k).1 >>> 0) % 2 = 1) =
          if (p 4).1 = 1 ∨ (p 4).1 = 2 then !decide ((k.1 >>> 0) % 2 = 1) else decide ((k.1 >>> 0) % 2 = 1)
        simp only [Nat.shiftRight_zero, hbit]; exact hdec _ b4 (by dsimp only [b4]; omega)
    have hphase_bit5 : ∀ k : Fin 32,
        pauli5PhaseGI p (bit5Equiv k) =
          giMul (pauliPhaseGI (p 0) (k.1 / 16 % 2 = 1))
            (giMul (pauliPhaseGI (p 1) (k.1 / 8 % 2 = 1))
              (giMul (pauliPhaseGI (p 2) (k.1 / 4 % 2 = 1))
                (giMul (pauliPhaseGI (p 3) (k.1 / 2 % 2 = 1))
                  (pauliPhaseGI (p 4) (k.1 % 2 = 1))))) := fun k => by
      have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
      have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      unfold pauli5PhaseGI bit5Equiv
      simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
        Nat.shiftRight_eq_div_pow]
      norm_num
    have h1 : (happyVᴴ * pauli5 p * happyV) a b =
        ∑ y : Fin 5 → Bool, happyVᴴ a (pauli5Flip p y) * giToC (pauli5PhaseGI p y) * happyV y b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply]
      have hinner : ∑ x : Fin 5 → Bool, happyVᴴ a x * pauli5 p x y =
          happyVᴴ a (pauli5Flip p y) * giToC (pauli5PhaseGI p y) := by
        simp only [h5app]
        rw [Finset.sum_eq_single (pauli5Flip p y)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
    rw [h1]
    simp only [happyPauliGI, hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change _ = (1 / 16 : ℂ) * giToC (Fin.foldl 32 (fun acc i => giAdd acc _) (0, 0))
    rw [hfold, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv bit5Equiv _ _ fun k => ?_
    have hbits := hphase_bit5 k
    have hvb : happyVInt (bit5Equiv k) b = happyVInt32 k b := hVint32 k b
    have hva : happyVInt (pauli5Flip p (bit5Equiv k)) a =
        happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a := by
      rw [← hbit5_flip, hVint32]
    simp only [Matrix.conjTranspose_apply, happyV, Matrix.of_apply, star_mul, hvb, hva, hbits]
    have hstar4 : star ((1 / 4 : ℂ)) = (1 / 4 : ℂ) := by simp
    have hstarInt : star (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) =
        (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) := by simp
    rw [hstar4, hstarInt]
    by_cases h0b : happyVInt32 k b = 0
    · simp [h0b, giToC]
    · by_cases h0a : happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a = 0
      · simp [h0b, h0a, giToC]
      · simp only [h0b, h0a, ↓reduceIte, hgiMulC]
        have hre : giToC (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a * happyVInt32 k b, 0) =
            (happyVInt32 (pauli5Flip32 (p 0) (p 1) (p 2) (p 3) (p 4) k) a : ℂ) * (happyVInt32 k b : ℂ) := by
          simp [giToC]
        rw [hre]; ring

private theorem pauli5_mul' (p q : Fin 5 → Fin 4) :
    pauli5 p * pauli5 q = giToC (pauli5MulPhase p q) • pauli5 (pauli5MulOp p q) := by
  have h1 : ∀ r s : Fin 4, pauliMat r * pauliMat s = giToC (pauliMul1 r s).1 • pauliMat (pauliMul1 r s).2 := by
    intro r s; fin_cases r <;> fin_cases s <;> ext a b <;> cases a <;> cases b <;>
      simp [Matrix.mul_apply, pauliMat, pauliX, pauliY, pauliZ, pauliMul1, giToC]
  have hgiMulC : ∀ x y : ℤ × ℤ, giToC (giMul x y) = giToC x * giToC y := fun x y => by
    simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc ((x.1 : ℂ) * y.1 - x.2 * y.2) + ((x.1 : ℂ) * y.2 + x.2 * y.1) * Complex.I
        = (x.1 : ℂ) * y.1 + (x.1 : ℂ) * y.2 * Complex.I + x.2 * y.1 * Complex.I +
            x.2 * y.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((x.1 : ℂ) + x.2 * Complex.I) * ((y.1 : ℂ) + y.2 * Complex.I) := by ring
  unfold pauli5
  rw [tensorN_mul]
  ext x y
  simp only [tensorN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h1,
    Fin.prod_univ_five, pauli5MulPhase, pauli5MulOp, hgiMulC]
  ring

/-- Master 16-entry syndrome/Pauli witness lemma for two-site channels `(D_a, D_b, I, I, I)`
and zero-interference single-unitary-plus-depolarizing channels `(U_a, D_b, I, I, I)`. -/
private theorem happyBulkStep_twoSite_master (a b : Fin 5) (hab : a ≠ b)
    (syn : Fin 16 → Fin 16) (cls : Fin 16 → Fin 4) (ph : Fin 16 → ℤ × ℤ)
    (hsyn_inj : ∀ p q : Fin 16, syn p = syn q → p = q)
    (hother : ∀ p : Fin 16, ∀ α : Fin 16, α ≠ syn p →
      let op := pauli5MulOp (happyErrIdx α) (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)
      commutesWithHappyStabs5 (op 0) (op 1) (op 2) (op 3) (op 4) = false)
    (hmain : ∀ p : Fin 16, ∀ u v : Bool,
      let t := twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩
      giMul (pauli5MulPhase (happyErrIdx (syn p)) t)
        (happyPauliGI (pauli5MulOp (happyErrIdx (syn p)) t) u v) =
      pauli16TargetGI (cls p) (ph p) u v)
    (hph : ∀ p : Fin 16, ph p = (1, 0) ∨ ph p = (-1, 0))
    (hc0 : (Finset.univ.filter fun p : Fin 16 => cls p = 0).card = 7)
    (hc1 : (Finset.univ.filter fun p : Fin 16 => cls p = 1).card = 3)
    (hc2 : (Finset.univ.filter fun p : Fin 16 => cls p = 2).card = 3)
    (hc3 : (Finset.univ.filter fun p : Fin 16 => cls p = 3).card = 3) :
    -- 1. Two depolarizing sites `(D_a, D_b, I, I, I)`
    happyBulkStep (fun i =>
      if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool ∧
    -- 2. Equal-Pauli-weight unitary at `a` and depolarizing at `b`
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ r : Fin 4, giToC (w r) • pauliMat r →
      (∀ r : Fin 4, (c * giToC (w r)) * star (c * giToC (w r)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = a then conjMap U else if i = b then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) ∧
    -- 3. Depolarizing at `a` and equal-Pauli-weight unitary at `b`
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ s : Fin 4, giToC (w s) • pauliMat s →
      (∀ s : Fin 4, (c * giToC (w s)) * star (c * giToC (w s)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = a then depolChannel Bool else if i = b then conjMap U
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) := by
  have hgiMulC : ∀ x y : ℤ × ℤ, giToC (giMul x y) = giToC x * giToC y := fun x y => by
    simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc ((x.1 : ℂ) * y.1 - x.2 * y.2) + ((x.1 : ℂ) * y.2 + x.2 * y.1) * Complex.I
        = (x.1 : ℂ) * y.1 + (x.1 : ℂ) * y.2 * Complex.I + x.2 * y.1 * Complex.I +
            x.2 * y.2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((x.1 : ℂ) + x.2 * Complex.I) * ((y.1 : ℂ) + y.2 * Complex.I) := by ring
  have hpauli_app : ∀ (r : Fin 4) (u v : Bool),
      pauliMat r u v = if u = pauliFlip r v then giToC (pauliPhaseGI r v) else 0 := by
    intro r u v; fin_cases r <;> cases u <;> cases v <;>
      simp [pauliMat, pauliX, pauliY, pauliZ, pauliFlip, pauliPhaseGI, giToC]
  -- Exact matrix `happyVᴴ * (happyError α)ᴴ * pauli5 (twoSiteIdx a b r s) * happyV`
  have hmat : ∀ (p : Fin 16) (α : Fin 16),
      happyVᴴ * (happyError α)ᴴ *
          pauli5 (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩) * happyV =
        if α = syn p then giToC (ph p) • pauliMat (cls p) else 0 := by
    intro p α
    have hEh : (happyError α)ᴴ = pauli5 (happyErrIdx α) := pauli5_herm' (happyErrIdx α)
    rw [hEh, Matrix.mul_assoc happyVᴴ, pauli5_mul']
    ext u v
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [happyV_pauli5_eval']
    by_cases hα : α = syn p
    · subst hα
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, hpauli_app]
      have hre : giToC (pauli5MulPhase (happyErrIdx (syn p))
            (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) *
          ((1 / 16 : ℂ) * giToC (happyPauliGI (pauli5MulOp (happyErrIdx (syn p))
            (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) u v)) =
          (1 / 16 : ℂ) * giToC (giMul (pauli5MulPhase (happyErrIdx (syn p))
            (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩))
            (happyPauliGI (pauli5MulOp (happyErrIdx (syn p))
              (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩)) u v)) := by
        rw [hgiMulC]; ring
      rw [hre, hmain p u v]
      unfold pauli16TargetGI
      by_cases hu : u = pauliFlip (cls p) v
      · simp only [hu, ↓reduceIte, hgiMulC]
        have h16 : giToC (16, 0) = (16 : ℂ) := by simp [giToC]
        rw [h16]; ring
      · simp [hu, giToC]
    · simp only [hα, ↓reduceIte, Matrix.zero_apply]
      have ho := hother p α hα
      simp [happyPauliGI, ho, giToC]
  -- Average of all 16 single-Pauli channels `(1/16) ∑_p conjMap (pauliMat (cls p))`
  have havg16 :
      (∑ p : Fin 16, (1 / 16 : ℂ) • conjMap (pauliMat (cls p))) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool := by
    have hgroup :
        (∑ p : Fin 16, (1 / 16 : ℂ) • conjMap (pauliMat (cls p))) =
        ∑ q : Fin 4, ((Finset.univ.filter fun p : Fin 16 => cls p = q).card : ℂ) •
          ((1 / 16 : ℂ) • conjMap (pauliMat q)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := (Finset.univ : Finset (Fin 4)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hconst : ∑ p ∈ Finset.univ.filter (fun p : Fin 16 => cls p = q),
          (1 / 16 : ℂ) • conjMap (pauliMat (cls p)) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin 16 => cls p = q),
          (1 / 16 : ℂ) • conjMap (pauliMat q) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hgroup]
    simp only [Fin.sum_univ_four, hc0, hc1, hc2, hc3, smul_smul, pauliMat]
    rw [depolChannel_eq_pauli_avg]
    ext X u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hconj_ph : ∀ (p : Fin 16), conjMap (giToC (ph p) • pauliMat (cls p)) = conjMap (pauliMat (cls p)) := by
    intro p
    ext X u v
    rcases hph p with hp | hp <;> simp [hp, giToC, conjMap_apply]
  have hp_chan : ∀ p : Fin 16,
      happyBulkStep (fun i => conjMap (pauliMat (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩ i))) =
        conjMap (pauliMat (cls p)) := by
    intro p
    rw [happyBulkStep_conjMap]
    change ∑ α : Fin 16, conjMap (happyVᴴ * (happyError α)ᴴ *
      pauli5 (twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩) * happyV) = _
    simp_rw [hmat p]
    rw [Finset.sum_eq_single (syn p)]
    · simp [hconj_ph p]
    · intro α _ hα; simp [hα]; ext X u v; simp [conjMap_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  let e16 : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun q => ⟨4 * q.1.1 + q.2.1, by omega⟩
      invFun := fun p => (⟨p.1 / 4, by omega⟩, ⟨p.1 % 4, by omega⟩)
      left_inv := fun ⟨r, s⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun p => Fin.ext (by dsimp; omega) }
  have h2depol :
      happyBulkStep (fun i =>
        if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool := by
    let w : Fin 5 → Fin 4 → ℂ := fun i r =>
      if i = a ∨ i = b then (1 / 4 : ℂ) else if r.1 = 0 then 1 else 0
    let P : Fin 5 → Fin 4 → Matrix Bool Bool ℂ := fun i r =>
      if i = a ∨ i = b then pauliMat r else 1
    have hfun : (fun i => if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
        fun i => ∑ r : Fin 4, w i r • conjMap (P i r) := by
      funext i
      by_cases hi : i = a ∨ i = b
      · simp only [hi, ↓reduceIte, w, P, Fin.sum_univ_four]
        rw [depolChannel_eq_pauli_avg]; simp [pauliMat, smul_add]
      · simp [hi, w, P]
    rw [hfun, happyBulkStep_sum_smul]
    let gOf (p : Fin 16) : Fin 5 → Fin 4 :=
      twoSiteIdx a b ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩
    have hginj : Function.Injective gOf := by
      intro p₁ p₂ h
      have ha := congrFun h a
      have hb := congrFun h b
      simp only [gOf, twoSiteIdx, ↓reduceIte, hab.symm] at ha hb
      have h1 : p₁.1 / 4 = p₂.1 / 4 := congrArg Fin.val ha
      have h2 : p₁.1 % 4 = p₂.1 % 4 := congrArg Fin.val hb
      exact Fin.ext (by omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image gOf))]
    · rw [Finset.sum_image (fun p₁ _ p₂ _ h => hginj h)]
      rw [← havg16]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hw : ∏ i : Fin 5, w i (gOf p i) = (1 / 16 : ℂ) := by
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
        have hrest : ∏ i ∈ (Finset.univ.erase a).erase b, w i (gOf p i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have h1 := (Finset.mem_erase.mp hi).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [w, gOf, twoSiteIdx, h1, h2]
        rw [hrest, mul_one]; simp [w]; norm_num
      have hPeq : (fun i => conjMap (P i (gOf p i))) =
          fun i => conjMap (pauliMat (gOf p i)) := by
        funext i
        by_cases hi : i = a ∨ i = b
        · simp [P, hi]
        · push Not at hi; simp [P, gOf, twoSiteIdx, hi.1, hi.2, pauliMat]
      rw [hw, hPeq, hp_chan p]
    · intro g _ hnot
      have hex : ∃ i, i ≠ a ∧ i ≠ b ∧ g i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hnot
        refine Finset.mem_image.mpr ⟨e16 (g a, g b), Finset.mem_univ _, ?_⟩
        funext i
        by_cases hia : i = a
        · rw [hia]
          have h1 : (⟨(e16 (g a, g b)).1 / 4, by omega⟩ : Fin 4) = g a :=
            Fin.ext (by change (4 * (g a).1 + (g b).1) / 4 = (g a).1; omega)
          simp [gOf, twoSiteIdx, h1]
        · by_cases hib : i = b
          · rw [hib]
            have h2 : (⟨(e16 (g a, g b)).1 % 4, by omega⟩ : Fin 4) = g b :=
              Fin.ext (by change (4 * (g a).1 + (g b).1) % 4 = (g b).1; omega)
            simp [gOf, twoSiteIdx, hab.symm, h2]
          · simp [gOf, twoSiteIdx, hia, hib, hall i hia hib]
      obtain ⟨i₀, ha0, hb0, hg0⟩ := hex
      have hw0 : ∏ i : Fin 5, w i (g i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [w, ha0, hb0, hg0]
      rw [hw0, zero_smul]
  refine ⟨h2depol, ?_, ?_⟩
  -- Part 2: `(U_a, D_b, I, I, I)` — zero interference across `r : Fin 4`!
  · intro U c w hU hw
    let wt : Fin 5 → Fin 4 → ℂ := fun i s =>
      if i = b then (1 / 4 : ℂ) else if s.1 = 0 then 1 else 0
    let M : Fin 5 → Fin 4 → Matrix Bool Bool ℂ := fun i s =>
      if i = a then U else if i = b then pauliMat s else 1
    have hfun : (fun i => if i = a then conjMap U else if i = b then depolChannel Bool
          else conjMap (1 : Matrix Bool Bool ℂ)) =
        fun i => ∑ s : Fin 4, wt i s • conjMap (M i s) := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [wt, M, hab]
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte, wt, M, Fin.sum_univ_four]
          rw [depolChannel_eq_pauli_avg]; simp [pauliMat, smul_add]
        · simp [hia, hib, wt, M]
    rw [hfun, happyBulkStep_sum_smul]
    let gOf (s : Fin 4) : Fin 5 → Fin 4 := fun i => if i = b then s else 0
    have hfilt :
        (∑ g : Fin 5 → Fin 4, (∏ i : Fin 5, wt i (g i)) • happyBulkStep (fun i => conjMap (M i (g i)))) =
        ∑ s : Fin 4, (1 / 4 : ℂ) •
          happyBulkStep (fun i => conjMap (if i = a then U else if i = b then pauliMat s else 1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image gOf))]
      · rw [Finset.sum_image (fun s₁ _ s₂ _ h => by simpa [gOf] using congrFun h b)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hwt : ∏ i : Fin 5, wt i (gOf s i) = (1 / 4 : ℂ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          have hrest : ∏ i ∈ Finset.univ.erase b, wt i (gOf s i) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [wt, gOf, (Finset.mem_erase.mp hi).1]
          rw [hrest, mul_one]; simp [wt]
        have hMeq : (fun i => conjMap (M i (gOf s i))) =
            fun i => conjMap (if i = a then U else if i = b then pauliMat s else 1) := by
          funext i; by_cases hia : i = a
          · subst hia; simp [M, gOf, hab]
          · by_cases hib : i = b <;> simp [M, gOf, hia, hib]
        rw [hwt, hMeq]
      · intro g _ hnot
        have hex : ∃ i, i ≠ b ∧ g i ≠ 0 := by
          by_contra hall; push Not at hall
          apply hnot
          refine Finset.mem_image.mpr ⟨g b, Finset.mem_univ _, ?_⟩
          funext i; by_cases hi : i = b
          · subst hi; simp [gOf]
          · simp [gOf, hi, hall i hi]
        obtain ⟨i₀, hi₀, hg0⟩ := hex
        have hw0 : ∏ i : Fin 5, wt i (g i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [wt, hi₀, hg0]
        rw [hw0, zero_smul]
    rw [hfilt]
    have hsplit_s : ∀ s : Fin 4,
        happyBulkStep (fun i => conjMap (if i = a then U else if i = b then pauliMat s else 1)) =
          ∑ r : Fin 4, (1 / 4 : ℂ) • conjMap (pauliMat (cls (e16 (r, s)))) := by
      intro s
      rw [happyBulkStep_conjMap]
      have hten : tensorN (fun i => if i = a then U else if i = b then pauliMat s else 1) =
          ∑ r : Fin 4, (c * giToC (w r)) • pauli5 (twoSiteIdx a b r s) := by
        ext x y
        simp only [tensorN, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          pauli5, twoSiteIdx]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, hU, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        have hrest : (∏ i ∈ Finset.univ.erase a,
            (if i = a then c • ∑ r, giToC (w r) • pauliMat r
             else if i = b then pauliMat s else (1 : Matrix Bool Bool ℂ)) (x i) (y i)) =
          ∏ i ∈ Finset.univ.erase a,
            pauliMat (if i = a then r else if i = b then s else 0) (x i) (y i) :=
          Finset.prod_congr rfl fun i hi => by
            have hne : i ≠ a := (Finset.mem_erase.mp hi).1
            by_cases hib : i = b
            · rw [hib]; simp [hab.symm]
            · simp [hne, hib, pauliMat]
        rw [hrest]; ring
      have hL : ∀ α : Fin 16,
          happyVᴴ * (happyError α)ᴴ *
              tensorN (fun i => if i = a then U else if i = b then pauliMat s else 1) * happyV =
            ∑ r : Fin 4, (if α = syn (e16 (r, s)) then
              (c * giToC (w r) * giToC (ph (e16 (r, s)))) • pauliMat (cls (e16 (r, s))) else 0) := by
        intro α
        rw [hten]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr : (⟨(e16 (r, s)).1 / 4, by omega⟩ : Fin 4) = r :=
          Fin.ext (by change (4 * r.1 + s.1) / 4 = r.1; omega)
        have hs : (⟨(e16 (r, s)).1 % 4, by omega⟩ : Fin 4) = s :=
          Fin.ext (by change (4 * r.1 + s.1) % 4 = s.1; omega)
        have hm := hmat (e16 (r, s)) α
        rw [hr, hs] at hm
        rw [hm]
        split_ifs <;> simp [smul_smul]
      simp_rw [hL]
      -- For each `α`, at most ONE `r : Fin 4` satisfies `α = syn (e16 (r, s))`!
      have hr_inj : Function.Injective (fun r : Fin 4 => syn (e16 (r, s))) := fun r₁ r₂ h => by
        have h1 := e16.injective (hsyn_inj _ _ h)
        exact congrArg Prod.fst h1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun r : Fin 4 => syn (e16 (r, s)))))]
      · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hr_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          ext X u v
          simp only [conjMap_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul]
          have hcoeff : (c * giToC (w r) * giToC (ph (e16 (r, s)))) *
              star (c * giToC (w r) * giToC (ph (e16 (r, s)))) = (1 / 4 : ℂ) := by
            have hph1 : giToC (ph (e16 (r, s))) * star (giToC (ph (e16 (r, s)))) = 1 := by
              rcases hph (e16 (r, s)) with h | h <;> simp [h, giToC]
            rw [star_mul]
            calc (c * giToC (w r) * giToC (ph (e16 (r, s)))) *
                  (star (giToC (ph (e16 (r, s)))) * star (c * giToC (w r)))
                = ((c * giToC (w r)) * star (c * giToC (w r))) *
                  (giToC (ph (e16 (r, s))) * star (giToC (ph (e16 (r, s))))) := by ring
              _ = (1 / 4 : ℂ) * 1 := by rw [hw r, hph1]
              _ = (1 / 4 : ℂ) := mul_one _
          calc star (c * giToC (w r) * giToC (ph (e16 (r, s)))) *
                (c * giToC (w r) * giToC (ph (e16 (r, s))) *
                  (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v)
              = ((c * giToC (w r) * giToC (ph (e16 (r, s)))) *
                  star (c * giToC (w r) * giToC (ph (e16 (r, s))))) *
                  (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v := by ring
            _ = (1 / 4 : ℂ) * (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v := by
                  rw [hcoeff]
        · intro r' _ hr'
          have hne : syn (e16 (r, s)) ≠ syn (e16 (r', s)) := fun h => hr' (hr_inj h).symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro α _ hnot
        have hz : ∑ r : Fin 4, (if α = syn (e16 (r, s)) then
            (c * giToC (w r) * giToC (ph (e16 (r, s)))) • pauliMat (cls (e16 (r, s))) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : α ≠ syn (e16 (r, s)) := fun h => hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h.symm⟩)
          simp [hne]
        rw [hz]; ext X u v; simp [conjMap_apply]
    simp_rw [hsplit_s, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← havg16]
    refine Fintype.sum_equiv e16 _ _ fun ⟨r, s⟩ => ?_
    norm_num
  -- Part 3: `(D_a, U_b, I, I, I)` — symmetric zero interference across `s : Fin 4`!
  · intro U c w hU hw
    let wt : Fin 5 → Fin 4 → ℂ := fun i r =>
      if i = a then (1 / 4 : ℂ) else if r.1 = 0 then 1 else 0
    let M : Fin 5 → Fin 4 → Matrix Bool Bool ℂ := fun i r =>
      if i = a then pauliMat r else if i = b then U else 1
    have hfun : (fun i => if i = a then depolChannel Bool else if i = b then conjMap U
          else conjMap (1 : Matrix Bool Bool ℂ)) =
        fun i => ∑ r : Fin 4, wt i r • conjMap (M i r) := by
      funext i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, wt, M, Fin.sum_univ_four]
        rw [depolChannel_eq_pauli_avg]; simp [pauliMat, smul_add]
      · by_cases hib : i = b
        · subst hib; simp [hia, wt, M]
        · simp [hia, hib, wt, M]
    rw [hfun, happyBulkStep_sum_smul]
    let gOf (r : Fin 4) : Fin 5 → Fin 4 := fun i => if i = a then r else 0
    have hfilt :
        (∑ g : Fin 5 → Fin 4, (∏ i : Fin 5, wt i (g i)) • happyBulkStep (fun i => conjMap (M i (g i)))) =
        ∑ r : Fin 4, (1 / 4 : ℂ) •
          happyBulkStep (fun i => conjMap (if i = a then pauliMat r else if i = b then U else 1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image gOf))]
      · rw [Finset.sum_image (fun r₁ _ r₂ _ h => by simpa [gOf] using congrFun h a)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hwt : ∏ i : Fin 5, wt i (gOf r i) = (1 / 4 : ℂ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ i ∈ Finset.univ.erase a, wt i (gOf r i) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [wt, gOf, (Finset.mem_erase.mp hi).1]
          rw [hrest, mul_one]; simp [wt]
        have hMeq : (fun i => conjMap (M i (gOf r i))) =
            fun i => conjMap (if i = a then pauliMat r else if i = b then U else 1) := by
          funext i; by_cases hia : i = a
          · rw [hia]; simp [M, gOf]
          · by_cases hib : i = b
            · rw [hib]; simp [M, gOf, hab.symm]
            · simp [M, gOf, hia, hib]
        rw [hwt, hMeq]
      · intro g _ hnot
        have hex : ∃ i, i ≠ a ∧ g i ≠ 0 := by
          by_contra hall; push Not at hall
          apply hnot
          refine Finset.mem_image.mpr ⟨g a, Finset.mem_univ _, ?_⟩
          funext i; by_cases hi : i = a
          · subst hi; simp [gOf]
          · simp [gOf, hi, hall i hi]
        obtain ⟨i₀, hi₀, hg0⟩ := hex
        have hw0 : ∏ i : Fin 5, wt i (g i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [wt, hi₀, hg0]
        rw [hw0, zero_smul]
    rw [hfilt]
    have hsplit_r : ∀ r : Fin 4,
        happyBulkStep (fun i => conjMap (if i = a then pauliMat r else if i = b then U else 1)) =
          ∑ s : Fin 4, (1 / 4 : ℂ) • conjMap (pauliMat (cls (e16 (r, s)))) := by
      intro r
      rw [happyBulkStep_conjMap]
      have hten : tensorN (fun i => if i = a then pauliMat r else if i = b then U else 1) =
          ∑ s : Fin 4, (c * giToC (w s)) • pauli5 (twoSiteIdx a b r s) := by
        ext x y
        simp only [tensorN, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          pauli5, twoSiteIdx]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
        simp only [hab.symm, ↓reduceIte, hU, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
        simp only [hab.symm, ↓reduceIte]
        have hrest : (∏ i ∈ Finset.univ.erase b,
            (if i = a then pauliMat r else if i = b then c • ∑ s, giToC (w s) • pauliMat s
             else (1 : Matrix Bool Bool ℂ)) (x i) (y i)) =
          ∏ i ∈ Finset.univ.erase b,
            pauliMat (if i = a then r else if i = b then s else 0) (x i) (y i) :=
          Finset.prod_congr rfl fun i hi => by
            have hne : i ≠ b := (Finset.mem_erase.mp hi).1
            by_cases hia : i = a <;> simp [hne, hia, pauliMat]
        rw [hrest]; ring
      have hL : ∀ α : Fin 16,
          happyVᴴ * (happyError α)ᴴ *
              tensorN (fun i => if i = a then pauliMat r else if i = b then U else 1) * happyV =
            ∑ s : Fin 4, (if α = syn (e16 (r, s)) then
              (c * giToC (w s) * giToC (ph (e16 (r, s)))) • pauliMat (cls (e16 (r, s))) else 0) := by
        intro α
        rw [hten]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hr : (⟨(e16 (r, s)).1 / 4, by omega⟩ : Fin 4) = r :=
          Fin.ext (by change (4 * r.1 + s.1) / 4 = r.1; omega)
        have hs : (⟨(e16 (r, s)).1 % 4, by omega⟩ : Fin 4) = s :=
          Fin.ext (by change (4 * r.1 + s.1) % 4 = s.1; omega)
        have hm := hmat (e16 (r, s)) α
        rw [hr, hs] at hm
        rw [hm]
        split_ifs <;> simp [smul_smul]
      simp_rw [hL]
      have hs_inj : Function.Injective (fun s : Fin 4 => syn (e16 (r, s))) := fun s₁ s₂ h => by
        have h1 := e16.injective (hsyn_inj _ _ h)
        exact congrArg Prod.snd h1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun s : Fin 4 => syn (e16 (r, s)))))]
      · rw [Finset.sum_image (fun s₁ _ s₂ _ h => hs_inj h)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte]
          ext X u v
          simp only [conjMap_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul]
          have hcoeff : (c * giToC (w s) * giToC (ph (e16 (r, s)))) *
              star (c * giToC (w s) * giToC (ph (e16 (r, s)))) = (1 / 4 : ℂ) := by
            have hph1 : giToC (ph (e16 (r, s))) * star (giToC (ph (e16 (r, s)))) = 1 := by
              rcases hph (e16 (r, s)) with h | h <;> simp [h, giToC]
            rw [star_mul]
            calc (c * giToC (w s) * giToC (ph (e16 (r, s)))) *
                  (star (giToC (ph (e16 (r, s)))) * star (c * giToC (w s)))
                = ((c * giToC (w s)) * star (c * giToC (w s))) *
                  (giToC (ph (e16 (r, s))) * star (giToC (ph (e16 (r, s))))) := by ring
              _ = (1 / 4 : ℂ) * 1 := by rw [hw s, hph1]
              _ = (1 / 4 : ℂ) := mul_one _
          calc star (c * giToC (w s) * giToC (ph (e16 (r, s)))) *
                (c * giToC (w s) * giToC (ph (e16 (r, s))) *
                  (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v)
              = ((c * giToC (w s) * giToC (ph (e16 (r, s)))) *
                  star (c * giToC (w s) * giToC (ph (e16 (r, s))))) *
                  (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v := by ring
            _ = (1 / 4 : ℂ) * (pauliMat (cls (e16 (r, s))) * X * (pauliMat (cls (e16 (r, s))))ᴴ) u v := by
                  rw [hcoeff]
        · intro s' _ hs'
          have hne : syn (e16 (r, s)) ≠ syn (e16 (r, s')) := fun h => hs' (hs_inj h).symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro α _ hnot
        have hz : ∑ s : Fin 4, (if α = syn (e16 (r, s)) then
            (c * giToC (w s) * giToC (ph (e16 (r, s)))) • pauliMat (cls (e16 (r, s))) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hne : α ≠ syn (e16 (r, s)) := fun h => hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h.symm⟩)
          simp [hne]
        rw [hz]; ext X u v; simp [conjMap_apply]
    simp_rw [hsplit_r, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type', ← havg16]
    refine Fintype.sum_equiv e16 _ _ fun ⟨r, s⟩ => ?_
    norm_num

private theorem happyBulkStep_pair01_master :
    happyBulkStep (fun i =>
      if i = 0 ∨ i = 1 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool ∧
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ r : Fin 4, giToC (w r) • pauliMat r →
      (∀ r : Fin 4, (c * giToC (w r)) * star (c * giToC (w r)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = 0 then conjMap U else if i = 1 then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) ∧
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ s : Fin 4, giToC (w s) • pauliMat s →
      (∀ s : Fin 4, (c * giToC (w s)) * star (c * giToC (w s)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = 0 then depolChannel Bool else if i = 1 then conjMap U
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) :=
  happyBulkStep_twoSite_master 0 1 (by decide) syn01 cls01_p ph01_p
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem happyBulkStep_pair02_master :
    happyBulkStep (fun i =>
      if i = 0 ∨ i = 2 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool ∧
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ r : Fin 4, giToC (w r) • pauliMat r →
      (∀ r : Fin 4, (c * giToC (w r)) * star (c * giToC (w r)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = 0 then conjMap U else if i = 2 then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) ∧
    (∀ (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ),
      U = c • ∑ s : Fin 4, giToC (w s) • pauliMat s →
      (∀ s : Fin 4, (c * giToC (w s)) * star (c * giToC (w s)) = (1 / 4 : ℂ)) →
      happyBulkStep (fun i =>
        if i = 0 then depolChannel Bool else if i = 2 then conjMap U
        else conjMap (1 : Matrix Bool Bool ℂ)) =
        (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool) :=
  happyBulkStep_twoSite_master 0 2 (by decide) syn02 cls02_p ph01_p
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem cliffordK_pauli_decomp' :
    cliffordK = (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
      ∑ r : Fin 4, giToC (kWeightGI r) • pauliMat r := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  ext a b
  simp only [cliffordK, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four]
  cases a <;> cases b <;>
    simp [cliffordKGI, kWeightGI, pauliMat, pauliX, pauliY, pauliZ, giToC] <;>
    (field_simp [hsq]; ring_nf; rw [Complex.I_sq]; ring)

private theorem cliffordK_conj_pauli_decomp' :
    cliffordKᴴ = (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) •
      ∑ r : Fin 4, giToC (kConjWeightGI r) • pauliMat r := by
  conv_lhs => rw [cliffordK_pauli_decomp']
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) : ℂ) =
      (1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) := by simp
  rw [hc]; congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_smul, pauliMat_herm']
  fin_cases r <;> simp [kWeightGI, kConjWeightGI, giToC]

private theorem kWeight_each_quarter (r : Fin 4) :
    (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) * giToC (kWeightGI r)) *
      star (((1 - Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) * giToC (kWeightGI r)) =
      (1 / 4 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  fin_cases r <;>
    (simp [kWeightGI, giToC]; field_simp [hsq0]; ring_nf; rw [hsq, Complex.I_sq]; norm_num)

private theorem kConjWeight_each_quarter (r : Fin 4) :
    (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) * giToC (kConjWeightGI r)) *
      star (((1 + Complex.I) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) * giToC (kConjWeightGI r)) =
      (1 / 4 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  fin_cases r <;>
    (simp [kConjWeightGI, giToC]; field_simp [hsq0]; ring_nf; rw [hsq, Complex.I_sq]; norm_num)

private theorem happyBulkStep_twoDepol_any (a b : Fin 5) (hab : a ≠ b) :
    happyBulkStep (fun i =>
      if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool := by
  have hdiff : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    generalize b - a = d at hne ⊢
    fin_cases d <;> simp at hne ⊢
  rcases hdiff with h | h | h | h
  · rw [← happyBulkStep_rot5 a]
    have hfun : (fun i : Fin 5 =>
        if i + a = a ∨ i + a = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 ∨ i = 1 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + a = a ↔ i = 0 := by simp
      have h2 : i + a = b ↔ i = 1 := by rw [← h]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2]
    rw [hfun]; exact happyBulkStep_pair01_master.1
  · rw [← happyBulkStep_rot5 a]
    have hfun : (fun i : Fin 5 =>
        if i + a = a ∨ i + a = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 ∨ i = 2 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + a = a ↔ i = 0 := by simp
      have h2 : i + a = b ↔ i = 2 := by rw [← h]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2]
    rw [hfun]; exact happyBulkStep_pair02_master.1
  · rw [← happyBulkStep_rot5 b]
    have hba : a - b = 2 := by rw [← neg_sub, h]; decide
    have hfun : (fun i : Fin 5 =>
        if i + b = a ∨ i + b = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 ∨ i = 2 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + b = b ↔ i = 0 := by simp
      have h2 : i + b = a ↔ i = 2 := by rw [← hba]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2, or_comm]
    rw [hfun]; exact happyBulkStep_pair02_master.1
  · rw [← happyBulkStep_rot5 b]
    have hba : a - b = 1 := by rw [← neg_sub, h]; decide
    have hfun : (fun i : Fin 5 =>
        if i + b = a ∨ i + b = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 ∨ i = 1 then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + b = b ↔ i = 0 := by simp
      have h2 : i + b = a ↔ i = 1 := by rw [← hba]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2, or_comm]
    rw [hfun]; exact happyBulkStep_pair01_master.1

private theorem happyBulkStep_unitary_depol_any (a b : Fin 5) (hab : a ≠ b)
    (U : Matrix Bool Bool ℂ) (c : ℂ) (w : Fin 4 → ℤ × ℤ)
    (hU : U = c • ∑ r : Fin 4, giToC (w r) • pauliMat r)
    (hw : ∀ r : Fin 4, (c * giToC (w r)) * star (c * giToC (w r)) = (1 / 4 : ℂ)) :
    happyBulkStep (fun i =>
      if i = a then conjMap U else if i = b then depolChannel Bool
      else conjMap (1 : Matrix Bool Bool ℂ)) =
      (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool := by
  have hdiff : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    generalize b - a = d at hne ⊢
    fin_cases d <;> simp at hne ⊢
  rcases hdiff with h | h | h | h
  · rw [← happyBulkStep_rot5 a]
    have hfun : (fun i : Fin 5 =>
        if i + a = a then conjMap U else if i + a = b then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 then conjMap U else if i = 1 then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + a = a ↔ i = 0 := by simp
      have h2 : i + a = b ↔ i = 1 := by rw [← h]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2]
    rw [hfun]; exact happyBulkStep_pair01_master.2.1 U c w hU hw
  · rw [← happyBulkStep_rot5 a]
    have hfun : (fun i : Fin 5 =>
        if i + a = a then conjMap U else if i + a = b then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 then conjMap U else if i = 2 then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + a = a ↔ i = 0 := by simp
      have h2 : i + a = b ↔ i = 2 := by rw [← h]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      simp [h1, h2]
    rw [hfun]; exact happyBulkStep_pair02_master.2.1 U c w hU hw
  · rw [← happyBulkStep_rot5 b]
    have hba : a - b = 2 := by rw [← neg_sub, h]; decide
    have hfun : (fun i : Fin 5 =>
        if i + b = a then conjMap U else if i + b = b then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 then depolChannel Bool else if i = 2 then conjMap U
        else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + b = b ↔ i = 0 := by simp
      have h2 : i + b = a ↔ i = 2 := by rw [← hba]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      by_cases hi0 : i = 0
      · subst hi0; simp [hab.symm]
      · simp [h1, h2, hi0]
    rw [hfun]; exact happyBulkStep_pair02_master.2.2 U c w hU hw
  · rw [← happyBulkStep_rot5 b]
    have hba : a - b = 1 := by rw [← neg_sub, h]; decide
    have hfun : (fun i : Fin 5 =>
        if i + b = a then conjMap U else if i + b = b then depolChannel Bool
        else conjMap (1 : Matrix Bool Bool ℂ)) =
      fun i => if i = 0 then depolChannel Bool else if i = 1 then conjMap U
        else conjMap (1 : Matrix Bool Bool ℂ) := by
      funext i
      have h1 : i + b = b ↔ i = 0 := by simp
      have h2 : i + b = a ↔ i = 1 := by rw [← hba]; constructor <;> intro heq <;> [exact eq_sub_of_add_eq heq; rw [heq, sub_add_cancel]]
      by_cases hi0 : i = 0
      · subst hi0; simp [hab.symm]
      · simp [h1, h2, hi0]
    rw [hfun]; exact happyBulkStep_pair01_master.2.2 U c w hU hw

/-- **Exact 243-Pattern Formula for `happyBulkStep` on `{conjMap K, conjMap 1, depolChannel}`.**
Every 5-site combination `f : Fin 5 → Fin 3` collapses strictly inside the 3-channel simplex,
depending *only* on the counts `nK` of `K` sites and `nI` of `I` sites! -/
theorem happyBulkStep_baseChan (f : Fin 5 → Fin 3) :
    let nK := (Finset.univ.filter fun i : Fin 5 => f i = 0).card
    let nI := (Finset.univ.filter fun i : Fin 5 => f i = 1).card
    happyBulkStep (fun i => baseChan (f i)) =
      if 4 ≤ nK then conjMap cliffordK
      else if nK = 3 then (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool
      else if 4 ≤ nI then conjMap (1 : Matrix Bool Bool ℂ)
      else if nI = 3 then (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) + (3 / 4 : ℂ) • depolChannel Bool
      else depolChannel Bool := by
  intro nK nI
  let SK := Finset.univ.filter fun i : Fin 5 => f i = 0
  let SI := Finset.univ.filter fun i : Fin 5 => f i = 1
  let SD := Finset.univ.filter fun i : Fin 5 => f i = 2
  have hsum_card : nK + nI + SD.card = 5 := by
    have hdisj1 : Disjoint SK SI := Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hdisj2 : Disjoint (SK ∪ SI) SD := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SK, SI, SD] at h1 h2
      rcases h1 with h | h <;> rw [h] at h2 <;> exact absurd h2 (by decide)
    have hunion : SK ∪ SI ∪ SD = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, SK, SI, SD]
      generalize f i = v; fin_cases v <;> simp
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hK_right : conjMap cliffordKᴴ ∘ₗ conjMap cliffordK = conjMap (1 : Matrix Bool Bool ℂ) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, conjMap_apply, Matrix.conjTranspose_conjTranspose]
    calc cliffordKᴴ * (cliffordK * X * cliffordKᴴ) * cliffordK
        = (cliffordKᴴ * cliffordK) * X * (cliffordKᴴ * cliffordK) := by simp [Matrix.mul_assoc]
      _ = 1 * X * 1ᴴ := by rw [cliffordK_unitary]; simp
  have h1_comp_K : conjMap (1 : Matrix Bool Bool ℂ) ∘ₗ conjMap cliffordK = conjMap cliffordK := by
    ext X a b; simp [conjMap_apply]
  have hD_comp_K : depolChannel Bool ∘ₗ conjMap cliffordK = depolChannel Bool :=
    depolChannel_comp_unitary' cliffordK cliffordK_unitary
  have hSI_card : SI.card = nI := rfl
  by_cases hD0 : SD.card = 0
  · -- All 32 deterministic patterns: reduce directly to `happy513_three_phase_channels`!
    have hno2 : ∀ i : Fin 5, f i ≠ 2 := fun i h => by
      have : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [Finset.card_eq_zero.mp hD0] at this; exact Finset.notMem_empty _ this
    have hfun : (fun i => baseChan (f i)) =
        fun i => conjMap (if i ∈ SI then (1 : Matrix Bool Bool ℂ) else cliffordK) := by
      funext i
      have h2 := hno2 i
      generalize hfi : f i = v at h2 ⊢
      fin_cases v
      · simp [baseChan, SI, hfi]
      · simp [baseChan, SI, hfi]
      · exact absurd rfl h2
    have heq : happyBulkStep (fun i => baseChan (f i)) = happyChannel SI := by
      unfold happyBulkStep happyChannel qubitTick
      rw [hfun, tensorChannel5_conjMap]
    rw [heq]
    have h32 := happy513_three_phase_channels SI
    by_cases hK4 : 4 ≤ nK
    · simp only [hK4, ↓reduceIte]; exact h32.1 (by omega)
    · by_cases hK3 : nK = 3
      · simp only [hK3, ↓reduceIte]; exact h32.2.1 (by omega)
      · by_cases hI4 : 4 ≤ nI
        · simp only [hK4, hK3, hI4, ↓reduceIte]; exact h32.2.2.2 (by omega)
        · have hI3 : nI = 3 := by omega
          simp only [hK4, hK3, hI3, ↓reduceIte]; exact h32.2.2.1 (by omega)
  · -- At least one depolarizing site (`SD.card ≥ 1`)
    by_cases hK4 : 4 ≤ nK
    · simp only [hK4, ↓reduceIte]
      have hD1 : SD.card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hD1
      have hfun : (fun i => baseChan (f i)) =
          fun i => (if i = j then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) ∘ₗ
            conjMap cliffordK := by
        funext i
        by_cases hij : i = j
        · subst hij
          have hmem : i ∈ SD := by rw [hj]; exact Finset.mem_singleton_self i
          have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
          simp [baseChan, hf2, hD_comp_K]
        · have hnotD : f i ≠ 2 := fun h => by
            have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hj] at hmem; exact hij (Finset.mem_singleton.mp hmem)
          have hnotI : f i ≠ 1 := fun h => by
            have : 1 ≤ nI := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            omega
          have hf0 : f i = 0 := by
            generalize f i = v at hnotI hnotD ⊢; fin_cases v <;> [rfl; exact absurd rfl hnotI; exact absurd rfl hnotD]
          simp [baseChan, hij, hf0, h1_comp_K]
      rw [hfun, happyBulkStep_comp_K, happyBulkStep_oneDepol_I j, h1_comp_K]
    · by_cases hK3 : nK = 3
      · simp only [hK4, ↓reduceIte]
        simp only [hK3, ↓reduceIte]
        have hI01 : nI = 0 ∨ nI = 1 := by omega
        rcases hI01 with hI0 | hI1
        · -- `(3, 0, 2)`: twist by `K` to `(0, 3, 2)`
          have hD2 : SD.card = 2 := by omega
          obtain ⟨a, b, hab, hSD⟩ := Finset.card_eq_two.mp hD2
          have hfun : (fun i => baseChan (f i)) =
              fun i => (if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ)) ∘ₗ
                conjMap cliffordK := by
            funext i
            by_cases hi : i = a ∨ i = b
            · have hmem : i ∈ SD := by rw [hSD]; rcases hi with rfl | rfl <;> simp
              have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
              simp [baseChan, hi, hf2, hD_comp_K]
            · have hnotD : f i ≠ 2 := fun h => hi (by
                have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
                rw [hSD] at hmem; simpa using hmem)
              have hnotI : f i ≠ 1 := fun h => by
                have : 1 ≤ nI := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
                omega
              have hf0 : f i = 0 := by
                generalize f i = v at hnotI hnotD ⊢; fin_cases v <;> [rfl; exact absurd rfl hnotI; exact absurd rfl hnotD]
              simp [baseChan, hi, hf0, h1_comp_K]
          rw [hfun, happyBulkStep_comp_K, happyBulkStep_twoDepol_any a b hab]
          ext X u v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
          have h1X := congrArg (fun Ψ => Ψ X) h1_comp_K
          have hDX := congrArg (fun Ψ => Ψ X) hD_comp_K
          simp only [LinearMap.comp_apply] at h1X hDX
          rw [h1X, hDX]
        · -- `(3, 1, 1)`: twist by `K` to `(Kᴴ at a, D at b, I elsewhere)`
          have hD1 : SD.card = 1 := by omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hSI_card.trans hI1)
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hD1
          have hab : a ≠ b := by
            intro heq; subst heq
            have h1m : a ∈ SI := by rw [ha]; exact Finset.mem_singleton_self a
            have h2m : a ∈ SD := by rw [hb]; exact Finset.mem_singleton_self a
            have h1 := (Finset.mem_filter.mp h1m).2
            have h2 := (Finset.mem_filter.mp h2m).2
            rw [h1] at h2; exact absurd h2 (by decide)
          have hfun : (fun i => baseChan (f i)) =
              fun i => (if i = a then conjMap cliffordKᴴ else if i = b then depolChannel Bool
                else conjMap (1 : Matrix Bool Bool ℂ)) ∘ₗ conjMap cliffordK := by
            funext i
            by_cases hia : i = a
            · subst hia
              have hmem : i ∈ SI := by rw [ha]; exact Finset.mem_singleton_self i
              have hf1 : f i = 1 := (Finset.mem_filter.mp hmem).2
              simp [baseChan, hf1, hK_right]
            · by_cases hib : i = b
              · subst hib
                have hmem : i ∈ SD := by rw [hb]; exact Finset.mem_singleton_self i
                have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
                simp [baseChan, hia, hf2, hD_comp_K]
              · have hnotI : f i ≠ 1 := fun h => by
                  have hmem : i ∈ SI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [ha] at hmem; exact hia (Finset.mem_singleton.mp hmem)
                have hnotD : f i ≠ 2 := fun h => by
                  have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [hb] at hmem; exact hib (Finset.mem_singleton.mp hmem)
                have hf0 : f i = 0 := by
                  generalize f i = v at hnotI hnotD ⊢; fin_cases v <;> [rfl; exact absurd rfl hnotI; exact absurd rfl hnotD]
                simp [baseChan, hia, hib, hf0, h1_comp_K]
          rw [hfun, happyBulkStep_comp_K,
            happyBulkStep_unitary_depol_any a b hab cliffordKᴴ _ kConjWeightGI
              cliffordK_conj_pauli_decomp' kConjWeight_each_quarter]
          ext X u v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
          have h1X := congrArg (fun Ψ => Ψ X) h1_comp_K
          have hDX := congrArg (fun Ψ => Ψ X) hD_comp_K
          simp only [LinearMap.comp_apply] at h1X hDX
          rw [h1X, hDX]
      · by_cases hI4 : 4 ≤ nI
        · simp only [hK4, hK3, hI4, ↓reduceIte]
          have hD1 : SD.card = 1 := by omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hD1
          have hfun : (fun i => baseChan (f i)) =
              fun i => if i = j then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
            funext i
            by_cases hij : i = j
            · subst hij
              have hmem : i ∈ SD := by rw [hj]; exact Finset.mem_singleton_self i
              have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
              simp [baseChan, hf2]
            · have hnotD : f i ≠ 2 := fun h => by
                have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                rw [hj] at hmem; exact hij (Finset.mem_singleton.mp hmem)
              have hnotK : f i ≠ 0 := fun h => by
                have : 1 ≤ nK := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
                omega
              have hf1 : f i = 1 := by
                generalize f i = v at hnotK hnotD ⊢; fin_cases v <;> [exact absurd rfl hnotK; rfl; exact absurd rfl hnotD]
              simp [baseChan, hij, hf1]
          rw [hfun]; exact happyBulkStep_oneDepol_I j
        · by_cases hI3 : nI = 3
          · simp only [hK4, hK3, hI4, ↓reduceIte]
            simp only [hI3, ↓reduceIte]
            have hK01 : nK = 0 ∨ nK = 1 := by omega
            rcases hK01 with hK0 | hK1
            · -- `(0, 3, 2)`
              have hD2 : SD.card = 2 := by omega
              obtain ⟨a, b, hab, hSD⟩ := Finset.card_eq_two.mp hD2
              have hfun : (fun i => baseChan (f i)) =
                  fun i => if i = a ∨ i = b then depolChannel Bool else conjMap (1 : Matrix Bool Bool ℂ) := by
                funext i
                by_cases hi : i = a ∨ i = b
                · have hmem : i ∈ SD := by rw [hSD]; rcases hi with rfl | rfl <;> simp
                  have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
                  simp [baseChan, hi, hf2]
                · have hnotD : f i ≠ 2 := fun h => hi (by
                    have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
                    rw [hSD] at hmem; simpa using hmem)
                  have hnotK : f i ≠ 0 := fun h => by
                    have : 1 ≤ nK := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
                    omega
                  have hf1 : f i = 1 := by
                    generalize f i = v at hnotK hnotD ⊢; fin_cases v <;> [exact absurd rfl hnotK; rfl; exact absurd rfl hnotD]
                  simp [baseChan, hi, hf1]
              rw [hfun]; exact happyBulkStep_twoDepol_any a b hab
            · -- `(1, 3, 1)`
              have hD1 : SD.card = 1 := by omega
              have hSK_card : SK.card = nK := rfl
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hSK_card.trans hK1)
              obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hD1
              have hab : a ≠ b := by
                intro heq; subst heq
                have h1m : a ∈ SK := by rw [ha]; exact Finset.mem_singleton_self a
                have h2m : a ∈ SD := by rw [hb]; exact Finset.mem_singleton_self a
                have h1 := (Finset.mem_filter.mp h1m).2
                have h2 := (Finset.mem_filter.mp h2m).2
                rw [h1] at h2; exact absurd h2 (by decide)
              have hfun : (fun i => baseChan (f i)) =
                  fun i => if i = a then conjMap cliffordK else if i = b then depolChannel Bool
                    else conjMap (1 : Matrix Bool Bool ℂ) := by
                funext i
                by_cases hia : i = a
                · subst hia
                  have hmem : i ∈ SK := by rw [ha]; exact Finset.mem_singleton_self i
                  have hf0 : f i = 0 := (Finset.mem_filter.mp hmem).2
                  simp [baseChan, hf0]
                · by_cases hib : i = b
                  · subst hib
                    have hmem : i ∈ SD := by rw [hb]; exact Finset.mem_singleton_self i
                    have hf2 : f i = 2 := (Finset.mem_filter.mp hmem).2
                    simp [baseChan, hia, hf2]
                  · have hnotK : f i ≠ 0 := fun h => by
                      have hmem : i ∈ SK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                      rw [ha] at hmem; exact hia (Finset.mem_singleton.mp hmem)
                    have hnotD : f i ≠ 2 := fun h => by
                      have hmem : i ∈ SD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                      rw [hb] at hmem; exact hib (Finset.mem_singleton.mp hmem)
                    have hf1 : f i = 1 := by
                      generalize f i = v at hnotK hnotD ⊢; fin_cases v <;> [exact absurd rfl hnotK; rfl; exact absurd rfl hnotD]
                    simp [baseChan, hia, hib, hf1]
              rw [hfun]
              exact happyBulkStep_unitary_depol_any a b hab cliffordK _ kWeightGI
                cliffordK_pauli_decomp' kWeight_each_quarter
          · -- All remaining 141 patterns: `nK ≤ 2 ∧ nI ≤ 2`!
            simp only [hK4, hK3, hI4, hI3, ↓reduceIte]
            exact happyBulkStep_baseChan_depol f (by omega) (by omega)

/-- The universal 5-linear `[[5,1,3]]` HaPPY RG polynomial on `Fin 5 → ℝ`:
`happyPoly a = ∑_{|S| ≥ 4} ∏_{i ∈ S} a_i ∏_{j ∉ S} (1 - a_j) + (1/4) ∑_{|S| = 3} ...`. -/
noncomputable def happyPoly (a : Fin 5 → ℝ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card),
    (∏ i ∈ S, a i) * ∏ j ∈ Sᶜ, (1 - a j)) +
  (1 / 4 : ℝ) *
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3),
      (∏ i ∈ S, a i) * ∏ j ∈ Sᶜ, (1 - a j)

/-- A 3-channel simplex combination `a • conjMap K + b • conjMap 1 + (1 - a - b) • D`. -/
noncomputable def simplexChan (a b : ℝ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  (a : ℂ) • conjMap cliffordK + (b : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) +
    ((1 - a - b : ℝ) : ℂ) • depolChannel Bool

private theorem sum_indicator_weight (a b : Fin 5 → ℝ) (k : Fin 3)
    (S : Finset (Fin 5)) :
    let w : Fin 5 → Fin 3 → ℂ := fun i r =>
      if r = 0 then (a i : ℂ) else if r = 1 then (b i : ℂ) else ((1 - a i - b i : ℝ) : ℂ)
    let x : Fin 5 → ℂ := fun i => w i k
    ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
        (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S),
        ∏ i : Fin 5, w i (f i) =
      (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j) := by
  intro w x
  have hsum1 : ∀ i : Fin 5, ∑ r : Fin 3, w i r = 1 := fun i => by
    simp only [Fin.sum_univ_three, w]; push_cast; ring
  have hsum_ne : ∀ j : Fin 5, ∑ r ∈ (Finset.univ : Finset (Fin 3)).erase k, w j r = 1 - x j := by
    intro j
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) (fun r => w j r) (Finset.mem_univ k)
    rw [hsum1 j] at this
    dsimp only [x]
    linear_combination this
  let Fset := (Finset.univ : Finset (Fin 5 → Fin 3)).filter
    (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S)
  let Gset : Finset (Fin 5 → Fin 3) :=
    Fintype.piFinset fun i : Fin 5 =>
      if i ∈ S then {k} else (Finset.univ : Finset (Fin 3)).erase k
  have hset_eq : Fset = Gset := by
    ext f
    simp only [Fset, Gset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · have : f i = k := by
          have := Finset.ext_iff.mp h i
          simpa [hi] using this.mpr hi
        simp [hi, this]
      · have : f i ≠ k := by
          intro heq
          have := Finset.ext_iff.mp h i
          exact hi ((this.mp (by simp [heq])))
        simp [hi, this]
    · intro h
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := h i
      by_cases hm : i ∈ S
      · simp only [hm, ↓reduceIte, Finset.mem_singleton] at hi
        simp [hm, hi]
      · simp only [hm, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp [hm, hi]
  change ∑ f ∈ Fset, ∏ i : Fin 5, w i (f i) = _
  rw [hset_eq, ← Finset.prod_univ_sum]
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => by simp [hi, x]
  · refine Finset.prod_congr rfl fun j hj => by
      have hnot : j ∉ S := Finset.mem_compl.mp hj
      simp only [hnot, ↓reduceIte, hsum_ne j]

/-- **Exact 3-Channel Simplex Closure of the `[[5,1,3]]` HaPPY RG Step.**
For *any* 5 child channels in the 3-channel simplex `a_i • conjMap K + b_i • conjMap 1 + (1 - a_i - b_i) • D`,
the exact induced bulk channel is `happyPoly a • conjMap K + happyPoly b • conjMap 1 + (1 - happyPoly a - happyPoly b) • D`. -/
theorem happyBulkStep_cone_closed (a b : Fin 5 → ℝ) :
    happyBulkStep (fun i => simplexChan (a i) (b i)) =
      simplexChan (happyPoly a) (happyPoly b) := by
  let w : Fin 5 → Fin 3 → ℂ := fun i r =>
    if r = 0 then (a i : ℂ) else if r = 1 then (b i : ℂ) else ((1 - a i - b i : ℝ) : ℂ)
  have hfun : (fun i => simplexChan (a i) (b i)) = fun i => ∑ r : Fin 3, w i r • baseChan r := by
    funext i; simp [simplexChan, baseChan, w, Fin.sum_univ_three]
  rw [hfun, happyBulkStep_sum_smul]
  have htotal : ∑ f : Fin 5 → Fin 3, ∏ i : Fin 5, w i (f i) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Fin.sum_univ_three, w]; push_cast; ring
  -- Expand each `happyBulkStep (baseChan ∘ f)` into exact `(coeffK, coeffI, coeffD)`!
  let cK (f : Fin 5 → Fin 3) : ℂ :=
    let nK := (Finset.univ.filter fun i : Fin 5 => f i = 0).card
    if 4 ≤ nK then 1 else if nK = 3 then (1 / 4 : ℂ) else 0
  let cI (f : Fin 5 → Fin 3) : ℂ :=
    let nI := (Finset.univ.filter fun i : Fin 5 => f i = 1).card
    if 4 ≤ nI then 1 else if nI = 3 then (1 / 4 : ℂ) else 0
  have hbase_decomp : ∀ f : Fin 5 → Fin 3,
      happyBulkStep (fun i => baseChan (f i)) =
        cK f • conjMap cliffordK + cI f • conjMap (1 : Matrix Bool Bool ℂ) +
          (1 - cK f - cI f) • depolChannel Bool := by
    intro f
    rw [happyBulkStep_baseChan f]
    dsimp only [cK, cI]
    set nK := (Finset.univ.filter fun i : Fin 5 => f i = 0).card
    set nI := (Finset.univ.filter fun i : Fin 5 => f i = 1).card
    have hle5 : nK + nI ≤ 5 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin 5 => f i = 0)
          (Finset.univ.filter fun i : Fin 5 => f i = 1) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
      calc nK + nI = ((Finset.univ.filter fun i : Fin 5 => f i = 0) ∪
              (Finset.univ.filter fun i : Fin 5 => f i = 1)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
        _ = 5 := by simp
    by_cases hK4 : 4 ≤ nK
    · have hI4 : ¬ 4 ≤ nI := by omega
      have hI3 : nI ≠ 3 := by omega
      simp [hK4, hI4, hI3]
    · by_cases hK3 : nK = 3
      · have hI4 : ¬ 4 ≤ nI := by omega
        have hI3 : nI ≠ 3 := by omega
        simp only [hK4, hI4, hI3, ↓reduceIte]
        simp only [hK3, ↓reduceIte, zero_smul, add_zero, sub_zero]
        have h34 : (3 / 4 : ℂ) = 1 - 1 / 4 := by norm_num
        rw [h34]
      · by_cases hI4 : 4 ≤ nI
        · simp [hK4, hK3, hI4]
        · by_cases hI3 : nI = 3
          · simp only [hK4, hK3, hI4, ↓reduceIte]
            simp only [hI3, ↓reduceIte, zero_smul, zero_add, sub_zero]
            have h34 : (3 / 4 : ℂ) = 1 - 1 / 4 := by norm_num
            rw [h34]
          · simp [hK4, hK3, hI4, hI3]
  simp_rw [hbase_decomp, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hcoeff : ∀ (k : Fin 3) (x : Fin 5 → ℝ),
      (∀ i, w i k = (x i : ℂ)) →
      ∑ f : Fin 5 → Fin 3, (∏ i : Fin 5, w i (f i)) *
          (let n := (Finset.univ.filter fun i : Fin 5 => f i = k).card
           if 4 ≤ n then (1 : ℂ) else if n = 3 then (1 / 4 : ℂ) else 0) =
        (happyPoly x : ℂ) := by
    intro k x hxk
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun f : Fin 5 → Fin 3 => Finset.univ.filter fun i : Fin 5 => f i = k)
      (t := (Finset.univ : Finset (Finset (Fin 5)))) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ S : Finset (Fin 5),
        ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
            (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S),
            (∏ i : Fin 5, w i (f i)) *
              (if 4 ≤ (Finset.univ.filter fun i : Fin 5 => f i = k).card then (1 : ℂ)
               else if (Finset.univ.filter fun i : Fin 5 => f i = k).card = 3 then (1 / 4 : ℂ) else 0) =
          (if 4 ≤ S.card then (1 : ℂ) else if S.card = 3 then (1 / 4 : ℂ) else 0) *
            ((∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ))) := by
      intro S
      have hcongr :
          ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
              (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S),
              (∏ i : Fin 5, w i (f i)) *
                (if 4 ≤ (Finset.univ.filter fun i : Fin 5 => f i = k).card then (1 : ℂ)
                 else if (Finset.univ.filter fun i : Fin 5 => f i = k).card = 3 then (1 / 4 : ℂ) else 0) =
          (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
              (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S),
              ∏ i : Fin 5, w i (f i)) *
            (if 4 ≤ S.card then (1 : ℂ) else if S.card = 3 then (1 / 4 : ℂ) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [(Finset.mem_filter.mp hf).2]
      rw [hcongr, sum_indicator_weight a b k S]
      dsimp only
      have hwk : ∀ i : Fin 5,
          (if k = 0 then (a i : ℂ) else if k = 1 then (b i : ℂ) else ((1 - a i - b i : ℝ) : ℂ)) =
            (x i : ℂ) := hxk
      simp_rw [hwk]
      ring
    simp_rw [hfib]
    unfold happyPoly
    push_cast
    rw [Finset.mul_sum]
    have hsplit :
        (∑ S : Finset (Fin 5),
          (if 4 ≤ S.card then (1 : ℂ) else if S.card = 3 then (1 / 4 : ℂ) else 0) *
            ((∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ)))) =
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card),
          (∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ))) +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3),
          (1 / 4 : ℂ) * ((∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 5) => 4 ≤ S.card)]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_filter.mp hS).2]
      · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun S : Finset (Fin 5) => ¬ 4 ≤ S.card) (fun S => S.card = 3)]
        have hzero : ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin 5) => ¬ 4 ≤ S.card).filter
            (fun S => ¬ S.card = 3),
            (if 4 ≤ S.card then (1 : ℂ) else if S.card = 3 then (1 / 4 : ℂ) else 0) *
              ((∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ))) = 0 :=
          Finset.sum_eq_zero fun S hS => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
            have h2 := (Finset.mem_filter.mp hS).2
            simp [h1, h2]
        rw [hzero, add_zero]
        have hfilt_eq : (Finset.univ.filter fun S : Finset (Fin 5) => ¬ 4 ≤ S.card).filter
            (fun S => S.card = 3) = Finset.univ.filter (fun S : Finset (Fin 5) => S.card = 3) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt_eq]
        refine Finset.sum_congr rfl fun S hS => by
          have h3 := (Finset.mem_filter.mp hS).2
          have h4 : ¬ 4 ≤ S.card := by omega
          simp [h3]
    exact hsplit
  have hA := hcoeff 0 a (fun i => by simp [w])
  have hB := hcoeff 1 b (fun i => by simp [w])
  have hC : ∑ f : Fin 5 → Fin 3, (∏ i : Fin 5, w i (f i)) * (1 - cK f - cI f) =
      ((1 - happyPoly a - happyPoly b : ℝ) : ℂ) := by
    have hexp : ∑ f : Fin 5 → Fin 3, (∏ i : Fin 5, w i (f i)) * (1 - cK f - cI f) =
        (∑ f : Fin 5 → Fin 3, ∏ i : Fin 5, w i (f i)) -
        (∑ f : Fin 5 → Fin 3, (∏ i : Fin 5, w i (f i)) * cK f) -
        (∑ f : Fin 5 → Fin 3, (∏ i : Fin 5, w i (f i)) * cI f) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hexp, htotal, hA, hB]
    push_cast; ring
  unfold simplexChan
  rw [hA, hB, hC]

end TensorChannel5

/-! ### Section 2: Arbitrary-Depth Radial HaPPY Trees, 125-Clock Stratification, and D12 Marginals -/

section RadialTree

/-- Explicit 16-term polynomial expansion of `happyPoly`. -/
theorem happyPoly_explicit (a : Fin 5 → ℝ) :
    happyPoly a =
      a 0 * a 1 * a 2 * a 3 * a 4 +
      (1 - a 0) * a 1 * a 2 * a 3 * a 4 +
      a 0 * (1 - a 1) * a 2 * a 3 * a 4 +
      a 0 * a 1 * (1 - a 2) * a 3 * a 4 +
      a 0 * a 1 * a 2 * (1 - a 3) * a 4 +
      a 0 * a 1 * a 2 * a 3 * (1 - a 4) +
      (1 / 4 : ℝ) * (
        (1 - a 0) * (1 - a 1) * a 2 * a 3 * a 4 +
        (1 - a 0) * a 1 * (1 - a 2) * a 3 * a 4 +
        (1 - a 0) * a 1 * a 2 * (1 - a 3) * a 4 +
        (1 - a 0) * a 1 * a 2 * a 3 * (1 - a 4) +
        a 0 * (1 - a 1) * (1 - a 2) * a 3 * a 4 +
        a 0 * (1 - a 1) * a 2 * (1 - a 3) * a 4 +
        a 0 * (1 - a 1) * a 2 * a 3 * (1 - a 4) +
        a 0 * a 1 * (1 - a 2) * (1 - a 3) * a 4 +
        a 0 * a 1 * (1 - a 2) * a 3 * (1 - a 4) +
        a 0 * a 1 * a 2 * (1 - a 3) * (1 - a 4)) := by
  let S4 : Finset (Finset (Fin 5)) :=
    {Finset.univ, {1, 2, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}}
  let S3 : Finset (Finset (Fin 5)) :=
    {{2, 3, 4}, {1, 3, 4}, {1, 2, 4}, {1, 2, 3}, {0, 3, 4},
     {0, 2, 4}, {0, 2, 3}, {0, 1, 4}, {0, 1, 3}, {0, 1, 2}}
  have hS4 : (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card) = S4 := by
    decide
  have hS3 : (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3) = S3 := by
    decide
  unfold happyPoly
  rw [hS4, hS3]
  have hterm : ∀ S : Finset (Fin 5),
      (∏ i ∈ S, a i) * ∏ j ∈ Sᶜ, (1 - a j) =
        ∏ i : Fin 5, if i ∈ S then a i else (1 - a i) := by
    intro S
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [hi]
    · refine Finset.prod_congr rfl fun j hj => by
        have hnot : j ∉ S := Finset.mem_compl.mp hj
        simp [hnot]
  have hsumS4 : ∀ g : Finset (Fin 5) → ℝ,
      ∑ S ∈ S4, g S = g Finset.univ + g {1, 2, 3, 4} + g {0, 2, 3, 4} +
        g {0, 1, 3, 4} + g {0, 1, 2, 4} + g {0, 1, 2, 3} := fun g => by
    dsimp only [S4]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  have hsumS3 : ∀ g : Finset (Fin 5) → ℝ,
      ∑ S ∈ S3, g S = g {2, 3, 4} + g {1, 3, 4} + g {1, 2, 4} + g {1, 2, 3} + g {0, 3, 4} +
        g {0, 2, 4} + g {0, 2, 3} + g {0, 1, 4} + g {0, 1, 3} + g {0, 1, 2} := fun g => by
    dsimp only [S3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  rw [hsumS4, hsumS3]
  simp_rw [hterm, Fin.prod_univ_five]
  simp

private theorem happyPoly_nonneg (a : Fin 5 → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) : 0 ≤ happyPoly a := by
  unfold happyPoly
  refine add_nonneg ?_ (mul_nonneg (by norm_num) ?_)
  · refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun i _ => ha0 i
    · exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha1 j)
  · refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun i _ => ha0 i
    · exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha1 j)

private theorem sum_indicator_weight_real (a b : Fin 5 → ℝ) (k : Fin 3) (S : Finset (Fin 5)) :
    let w : Fin 5 → Fin 3 → ℝ := fun i r =>
      if r = 0 then a i else if r = 1 then b i else 1 - a i - b i
    let x : Fin 5 → ℝ := fun i => w i k
    ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
        (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S),
        ∏ i : Fin 5, w i (f i) =
      (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j) := by
  intro w x
  have hC := sum_indicator_weight a b k S
  have hre := congrArg Complex.re hC
  have hcast : ∀ f : Fin 5 → Fin 3,
      (∏ i : Fin 5,
        (if f i = 0 then (a i : ℂ) else if f i = 1 then (b i : ℂ) else ((1 - a i - b i : ℝ) : ℂ))) =
        ((∏ i : Fin 5, w i (f i) : ℝ) : ℂ) := fun f => by
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [w]
    split_ifs <;> push_cast <;> rfl
  have hcast_x : ∀ i : Fin 5,
      (if k = 0 then (a i : ℂ) else if k = 1 then (b i : ℂ) else ((1 - a i - b i : ℝ) : ℂ)) =
        ((x i : ℝ) : ℂ) := fun i => by
    dsimp only [x, w]; split_ifs <;> push_cast <;> rfl
  dsimp only at hre
  simp_rw [hcast, hcast_x] at hre
  rw [← Complex.ofReal_sum] at hre
  have hprod_cast :
      (∏ i ∈ S, (x i : ℂ)) * ∏ j ∈ Sᶜ, (1 - (x j : ℂ)) =
        (((∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod_cast, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

private theorem happyPoly_add_le_one (a b : Fin 5 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + b i ≤ 1) :
    happyPoly a + happyPoly b ≤ 1 := by
  let w : Fin 5 → Fin 3 → ℝ := fun i r =>
    if r = 0 then a i else if r = 1 then b i else 1 - a i - b i
  have hw_nonneg : ∀ i r, 0 ≤ w i r := fun i r => by
    dsimp only [w]
    split_ifs
    · exact ha i
    · exact hb i
    · linarith [hab i]
  have hprod_nonneg : ∀ f : Fin 5 → Fin 3, 0 ≤ ∏ i : Fin 5, w i (f i) :=
    fun f => Finset.prod_nonneg fun i _ => hw_nonneg i (f i)
  have htotal : ∑ f : Fin 5 → Fin 3, ∏ i : Fin 5, w i (f i) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Fin.sum_univ_three, w]
  have hle_maj : ∀ (k : Fin 3) (x : Fin 5 → ℝ), (∀ i, w i k = x i) →
      (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) →
      happyPoly x ≤ ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
        (fun f => 3 ≤ (Finset.univ.filter fun i : Fin 5 => f i = k).card),
        ∏ i : Fin 5, w i (f i) := by
    intro k x hxk hx0 hx1
    have hsplit_maj :
        ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin 3)).filter
            (fun f => 3 ≤ (Finset.univ.filter fun i : Fin 5 => f i = k).card),
            ∏ i : Fin 5, w i (f i) =
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card),
            (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j)) +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3),
            (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j) := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card))
          ((Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3)) :=
        Finset.disjoint_filter.mpr fun S _ h4 h3 => by omega
      have hunion :
          ((Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 4 ≤ S.card)) ∪
          ((Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3)) =
          (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 3 ≤ S.card) := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← Finset.sum_union hdisj, hunion]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun f : Fin 5 → Fin 3 => Finset.univ.filter fun i : Fin 5 => f i = k)
        (t := (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => 3 ≤ S.card))
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hfilt_eq :
          ((Finset.univ : Finset (Fin 5 → Fin 3)).filter
              (fun f => 3 ≤ (Finset.univ.filter fun i : Fin 5 => f i = k).card)).filter
              (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S) =
          (Finset.univ : Finset (Fin 5 → Fin 3)).filter
              (fun f => Finset.univ.filter (fun i : Fin 5 => f i = k) = S) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hS).2
      rw [hfilt_eq]
      have hind := sum_indicator_weight_real a b k S
      dsimp only at hind
      rw [hind]
      have hxk' : ∀ i : Fin 5,
          (if k = 0 then a i else if k = 1 then b i else 1 - a i - b i) = x i := hxk
      simp_rw [hxk']
    rw [hsplit_maj, happyPoly]
    have hnonneg3 : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S => S.card = 3),
        (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j) :=
      Finset.sum_nonneg fun S _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => hx0 i)
        (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hx1 j))
    linarith
  have ha1 : ∀ i, a i ≤ 1 := fun i => by linarith [hb i, hab i]
  have hb1 : ∀ i, b i ≤ 1 := fun i => by linarith [ha i, hab i]
  have hA := hle_maj 0 a (fun i => by simp [w]) ha ha1
  have hB := hle_maj 1 b (fun i => by simp [w]) hb hb1
  let F0 := (Finset.univ : Finset (Fin 5 → Fin 3)).filter
    (fun f => 3 ≤ (Finset.univ.filter fun i : Fin 5 => f i = 0).card)
  let F1 := (Finset.univ : Finset (Fin 5 → Fin 3)).filter
    (fun f => 3 ≤ (Finset.univ.filter fun i : Fin 5 => f i = 1).card)
  have hdisj : Disjoint F0 F1 := by
    refine Finset.disjoint_filter.mpr fun f _ h0 h1 => ?_
    have hd : Disjoint (Finset.univ.filter fun i : Fin 5 => f i = 0)
        (Finset.univ.filter fun i : Fin 5 => f i = 1) :=
      Finset.disjoint_filter.mpr fun i _ hi0 hi1 => by rw [hi0] at hi1; exact absurd hi1 (by decide)
    have hle5 : (Finset.univ.filter fun i : Fin 5 => f i = 0).card +
        (Finset.univ.filter fun i : Fin 5 => f i = 1).card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hd]
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  have hsum_le : (∑ f ∈ F0, ∏ i : Fin 5, w i (f i)) +
      (∑ f ∈ F1, ∏ i : Fin 5, w i (f i)) ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← htotal]
    exact Finset.sum_le_univ_sum_of_nonneg hprod_nonneg
  linarith

/-- Any point `(a, b)` in the 2-simplex `{a ≥ 0, b ≥ 0, a + b ≤ 1}` defines a lawful CPTP channel. -/
theorem isChannel_simplexChan (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    IsChannel (simplexChan a b) where
  cp :=
    ((isChannel_conjMap_of_isometry cliffordK cliffordK_unitary).cp.smul ha).add
      ((isChannel_conjMap_of_isometry (1 : Matrix Bool Bool ℂ) (by simp)).cp.smul hb) |>.add
      ((isChannel_depolChannel Bool).cp.smul (by linarith : 0 ≤ 1 - a - b))
  tp X := by
    simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul,
      (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary).tp X,
      (isChannel_conjMap_of_isometry (1 : Matrix Bool Bool ℂ) (by simp)).tp X,
      (isChannel_depolChannel Bool).tp X]
    push_cast; ring

/-- Every simplex channel preserves the maximally mixed internal wire marginal `I / 2`. -/
theorem simplexChan_preserves_uniform (a b : ℝ) :
    simplexChan a b (Density.uniform Bool).val = (Density.uniform Bool).val := by
  have hK_right : cliffordK * cliffordKᴴ = 1 := mul_eq_one_comm.mp cliffordK_unitary
  have hK_unif : conjMap cliffordK (Density.uniform Bool).val = (Density.uniform Bool).val := by
    simp [conjMap_apply, Density.uniform_val, hK_right]
  have h1_unif : conjMap (1 : Matrix Bool Bool ℂ) (Density.uniform Bool).val =
      (Density.uniform Bool).val := by simp [conjMap_apply]
  simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, hK_unif, h1_unif,
    depolChannel_preserves_uniform, ← add_smul]
  have h1 : (a : ℂ) + (b : ℂ) + ((1 - a - b : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h1, one_smul]

private theorem cliffordK_nontrivial' :
    conjMap cliffordK ≠ conjMap (1 : Matrix Bool Bool ℂ) := by
  have h := happy513_unconditional_three_zone_separation.2.2.2.2.2.2.1.2.2.1
  rw [(happy513_three_phase_channels Finset.univ).2.2.2 (by decide),
    (happy513_three_phase_channels ∅).1 (by decide)] at h
  exact Ne.symm h

private theorem simplexChan_zero_left_choi_not_pure (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ¬ IsPure (choiState (simplexChan 0 b) (isChannel_simplexChan 0 b le_rfl hb0 (by linarith))) := by
  intro hpure
  have hchoi_val : ∀ (x y x' y' : Bool),
      (choiState (simplexChan 0 b)
        (isChannel_simplexChan 0 b le_rfl hb0 (by linarith))).val (x, y) (x', y') =
      (b : ℂ) * (bellState Bool).val (x, y) (x', y') +
        ((1 - b : ℝ) : ℂ) * (Density.uniform (Bool × Bool)).val (x, y) (x', y') := by
    intro x y x' y'
    have h1 : (choiState (conjMap (1 : Matrix Bool Bool ℂ))
        (isChannel_conjMap_of_isometry 1 (by simp))).val (x, y) (x', y') =
        (bellState Bool).val (x, y) (x', y') := by
      rw [choiState_apply, bellState_apply]
      cases x <;> cases y <;> cases x' <;> cases y' <;> simp [conjMap_apply, unitMat]
    have h2 : (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val (x, y) (x', y') =
        (Density.uniform (Bool × Bool)).val (x, y) (x', y') := by
      rw [choiState_depolChannel]
    rw [← h1, ← h2, choiState_apply, choiState_apply, choiState_apply]
    simp only [simplexChan, Complex.ofReal_zero, zero_smul, zero_add, sub_zero,
      LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hmul := congrFun (congrFun hpure.mul_self (false, false)) (false, false)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hmul
  simp only [Fintype.sum_bool, hchoi_val, bellState_apply, Density.uniform_val, Matrix.smul_apply,
    Matrix.one_apply, Fintype.card_bool, Fintype.card_prod, Nat.cast_ofNat, smul_eq_mul] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    ↓reduceIte, Bool.false_eq_true, and_self, and_false, false_and] at hre
  norm_num at hre
  nlinarith

private theorem simplexChan_zero_right_choi_not_pure (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ¬ IsPure (choiState (simplexChan a 0) (isChannel_simplexChan a 0 ha0 le_rfl (by linarith))) := by
  intro hpure
  have hcomp : conjMap cliffordKᴴ ∘ₗ simplexChan a 0 = simplexChan 0 a := by
    ext X u v
    have hK_mul : conjMap cliffordKᴴ (conjMap cliffordK X) = X := by
      simp only [conjMap_apply, Matrix.conjTranspose_conjTranspose]
      calc cliffordKᴴ * (cliffordK * X * cliffordKᴴ) * cliffordK
          = (cliffordKᴴ * cliffordK) * X * (cliffordKᴴ * cliffordK) := by simp [Matrix.mul_assoc]
        _ = X := by rw [cliffordK_unitary, Matrix.one_mul, Matrix.mul_one]
    have hK_dep : conjMap cliffordKᴴ (depolChannel Bool X) = depolChannel Bool X := by
      simp only [depolChannel, traceSupplement_apply, Matrix.one_mul, Density.uniform_val,
        conjMap_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.conjTranspose_conjTranspose, cliffordK_unitary]
    have h1X : conjMap (1 : Matrix Bool Bool ℂ) X = X := by simp [conjMap_apply]
    simp only [simplexChan, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add, sub_zero, map_add, map_smul,
      hK_mul, hK_dep, h1X]
  apply simplexChan_zero_left_choi_not_pure a ha0 ha1
  obtain ⟨ψ, hψ⟩ := hpure
  refine ⟨((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ) *ᵥ ψ, ?_⟩
  have hchoi_eq :
      (choiState (simplexChan 0 a) (isChannel_simplexChan 0 a le_rfl ha0 (by linarith))).val =
        ampliate Bool (conjMap cliffordKᴴ)
          (choiState (simplexChan a 0) (isChannel_simplexChan a 0 ha0 le_rfl (by linarith))).val := by
    change ampliate Bool (simplexChan 0 a) (bellState Bool).val =
      ampliate Bool (conjMap cliffordKᴴ) (ampliate Bool (simplexChan a 0) (bellState Bool).val)
    rw [← LinearMap.comp_apply, ← ampliate_comp, hcomp]
  rw [hchoi_eq, hψ, ampliate_conjMap]
  change ((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ) * Matrix.vecMulVec ψ (star ψ) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ cliffordKᴴ)ᴴ = _
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- A boundary clock-freeze pattern on a depth-`L` 5-ary radial HaPPY tree (`5^L` boundary clocks).
At depth `0`, `true` denotes a frozen boundary clock (`conjMap 1`) and `false` denotes
an active ticking clock (`conjMap cliffordK`). -/
def BoundaryTree : ℕ → Type
  | 0 => Bool
  | L + 1 => Fin 5 → BoundaryTree L

/-- Exact recursive channel of a depth-`L` radial HaPPY tree obtained by iterated
`[[5,1,3]]` tensor-channel contraction (`happyBulkStep`) from the `5^L` boundary leaves. -/
noncomputable def happyTreeChannel : (L : ℕ) → BoundaryTree L →
    (Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ)
  | 0, true => conjMap (1 : Matrix Bool Bool ℂ)
  | 0, false => conjMap cliffordK
  | L + 1, T => happyBulkStep fun i => happyTreeChannel L (T i)

/-- Exact recursive tick coefficient `a(T)` of a depth-`L` radial HaPPY tree. -/
noncomputable def treeTickCoeff : (L : ℕ) → BoundaryTree L → ℝ
  | 0, true => 0
  | 0, false => 1
  | L + 1, T => happyPoly fun i => treeTickCoeff L (T i)

/-- Exact recursive freeze coefficient `b(T)` of a depth-`L` radial HaPPY tree. -/
noncomputable def treeFreezeCoeff : (L : ℕ) → BoundaryTree L → ℝ
  | 0, true => 1
  | 0, false => 0
  | L + 1, T => happyPoly fun i => treeFreezeCoeff L (T i)

theorem treeCoeffs_in_simplex : ∀ (L : ℕ) (T : BoundaryTree L),
    0 ≤ treeTickCoeff L T ∧ 0 ≤ treeFreezeCoeff L T ∧
      treeTickCoeff L T + treeFreezeCoeff L T ≤ 1
  | 0, false => by simp [treeTickCoeff, treeFreezeCoeff]
  | 0, true => by simp [treeTickCoeff, treeFreezeCoeff]
  | L + 1, T => by
    have ih := fun i => treeCoeffs_in_simplex L (T i)
    refine ⟨happyPoly_nonneg _ (fun i => (ih i).1) (fun i => by linarith [(ih i).2.1, (ih i).2.2]),
      happyPoly_nonneg _ (fun i => (ih i).2.1) (fun i => by linarith [(ih i).1, (ih i).2.2]),
      happyPoly_add_le_one _ _ (fun i => (ih i).1) (fun i => (ih i).2.1) (fun i => (ih i).2.2)⟩

/-- **Exact Arbitrary-Depth Radial HaPPY Tree Contraction.**
For every depth `L : ℕ` and every boundary clock-freeze tree `T : BoundaryTree L` on `5^L`
boundary clocks, the iterated `[[5,1,3]]` channel equals the exact closed-form simplex channel
`simplexChan (treeTickCoeff L T) (treeFreezeCoeff L T)`. -/
theorem happyTreeChannel_exact : ∀ (L : ℕ) (T : BoundaryTree L),
    happyTreeChannel L T = simplexChan (treeTickCoeff L T) (treeFreezeCoeff L T)
  | 0, false => by
    simp [happyTreeChannel, treeTickCoeff, treeFreezeCoeff, simplexChan]
  | 0, true => by
    simp [happyTreeChannel, treeTickCoeff, treeFreezeCoeff, simplexChan]
  | L + 1, T => by
    simp only [happyTreeChannel, treeTickCoeff, treeFreezeCoeff]
    have hfun : (fun i : Fin 5 => happyTreeChannel L (T i)) =
        fun i => simplexChan (treeTickCoeff L (T i)) (treeFreezeCoeff L (T i)) :=
      funext fun i => happyTreeChannel_exact L (T i)
    rw [hfun, happyBulkStep_cone_closed]

/-- Every depth-`L` radial HaPPY tree induces a lawful `Anamnesis.IsChannel`. -/
theorem isChannel_happyTreeChannel (L : ℕ) (T : BoundaryTree L) :
    IsChannel (happyTreeChannel L T) := by
  rw [happyTreeChannel_exact L T]
  have h := treeCoeffs_in_simplex L T
  exact isChannel_simplexChan _ _ h.1 h.2.1 h.2.2

/-- Every depth-`L` radial HaPPY tree preserves the maximally mixed internal wire marginal `I / 2`. -/
theorem happyTreeChannel_preserves_uniform (L : ℕ) (T : BoundaryTree L) :
    happyTreeChannel L T (Density.uniform Bool).val = (Density.uniform Bool).val := by
  rw [happyTreeChannel_exact L T]
  exact simplexChan_preserves_uniform _ _

/-! #### Explicit 125-Clock (Depth-3) Simultaneous Three-Zone Stratification & Inward Migration -/

/-- Depth-1 outer block with 0 frozen clocks (`(a, b) = (1, 0)` → exact `conjMap K`). -/
def outerTick : BoundaryTree 1 := fun _ => false

/-- Depth-1 outer block with 4 frozen clocks (`(a, b) = (0, 1)` → exact `conjMap 1`). -/
def outerFreeze : BoundaryTree 1 := fun i => decide (i ≠ 4)

/-- Depth-2 middle block with all 5 active sub-blocks (`(a, b) = (1, 0)` → exact `conjMap K`). -/
def midTick : BoundaryTree 2 := fun _ => outerTick

/-- Depth-2 middle block with 2 frozen + 3 active sub-blocks (`(a, b) = (1/4, 0)` → stretched horizon). -/
def midHorizon : BoundaryTree 2 := fun i => if i = 0 ∨ i = 1 then outerFreeze else outerTick

/-- Single 125-clock depth-3 boundary tree realizing all three radial zones simultaneously:
outer rind `pat3Zone 0 0` (`r = 2`, exact freeze), stretched horizon `pat3Zone 0` (`r = 1`,
`(1/4) conjMap K + (3/4) D`), and deep bulk core `pat3Zone` (`r = 0`, exact `conjMap K`). -/
def pat3Zone : BoundaryTree 3 := fun i => if i = 0 then midHorizon else midTick

/-- Migrated 125-clock depth-3 boundary tree (freezing a second sector, 16 frozen clocks total):
the stretched horizon migrates inward to the deep bulk core with `(a, b) = (37/64, 0)`. -/
def patMigrated : BoundaryTree 3 := fun i => if i = 0 ∨ i = 1 then midHorizon else midTick

private theorem outerTick_coeffs :
    treeTickCoeff 1 outerTick = 1 ∧ treeFreezeCoeff 1 outerTick = 0 := by
  change happyPoly (fun i => treeTickCoeff 0 (outerTick i)) = 1 ∧
    happyPoly (fun i => treeFreezeCoeff 0 (outerTick i)) = 0
  rw [happyPoly_explicit, happyPoly_explicit]
  simp [outerTick, treeTickCoeff, treeFreezeCoeff]

private theorem outerFreeze_coeffs :
    treeTickCoeff 1 outerFreeze = 0 ∧ treeFreezeCoeff 1 outerFreeze = 1 := by
  change happyPoly (fun i => treeTickCoeff 0 (outerFreeze i)) = 0 ∧
    happyPoly (fun i => treeFreezeCoeff 0 (outerFreeze i)) = 1
  rw [happyPoly_explicit, happyPoly_explicit]
  have hf : outerFreeze 0 = true ∧ outerFreeze 1 = true ∧ outerFreeze 2 = true ∧
      outerFreeze 3 = true ∧ outerFreeze 4 = false := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  simp [treeTickCoeff, treeFreezeCoeff]

private theorem midTick_coeffs :
    treeTickCoeff 2 midTick = 1 ∧ treeFreezeCoeff 2 midTick = 0 := by
  change happyPoly (fun i => treeTickCoeff 1 (midTick i)) = 1 ∧
    happyPoly (fun i => treeFreezeCoeff 1 (midTick i)) = 0
  rw [happyPoly_explicit, happyPoly_explicit]
  simp only [midTick, outerTick_coeffs.1, outerTick_coeffs.2]
  norm_num

private theorem midHorizon_coeffs :
    treeTickCoeff 2 midHorizon = 1 / 4 ∧ treeFreezeCoeff 2 midHorizon = 0 := by
  change happyPoly (fun i => treeTickCoeff 1 (midHorizon i)) = 1 / 4 ∧
    happyPoly (fun i => treeFreezeCoeff 1 (midHorizon i)) = 0
  rw [happyPoly_explicit, happyPoly_explicit]
  have h0 : midHorizon 0 = outerFreeze := by simp [midHorizon]
  have h1 : midHorizon 1 = outerFreeze := by simp [midHorizon]
  have h2 : midHorizon 2 = outerTick := by simp [midHorizon]
  have h3 : midHorizon 3 = outerTick := by simp [midHorizon]
  have h4 : midHorizon 4 = outerTick := by simp [midHorizon]
  rw [h0, h1, h2, h3, h4, outerFreeze_coeffs.1, outerFreeze_coeffs.2,
    outerTick_coeffs.1, outerTick_coeffs.2]
  norm_num

private theorem pat3Zone_coeffs :
    treeTickCoeff 3 pat3Zone = 1 ∧ treeFreezeCoeff 3 pat3Zone = 0 := by
  change happyPoly (fun i => treeTickCoeff 2 (pat3Zone i)) = 1 ∧
    happyPoly (fun i => treeFreezeCoeff 2 (pat3Zone i)) = 0
  rw [happyPoly_explicit, happyPoly_explicit]
  have h0 : pat3Zone 0 = midHorizon := by simp [pat3Zone]
  have h1 : pat3Zone 1 = midTick := by simp [pat3Zone]
  have h2 : pat3Zone 2 = midTick := by simp [pat3Zone]
  have h3 : pat3Zone 3 = midTick := by simp [pat3Zone]
  have h4 : pat3Zone 4 = midTick := by simp [pat3Zone]
  rw [h0, h1, h2, h3, h4, midHorizon_coeffs.1, midHorizon_coeffs.2,
    midTick_coeffs.1, midTick_coeffs.2]
  norm_num

private theorem patMigrated_coeffs :
    treeTickCoeff 3 patMigrated = 37 / 64 ∧ treeFreezeCoeff 3 patMigrated = 0 := by
  change happyPoly (fun i => treeTickCoeff 2 (patMigrated i)) = 37 / 64 ∧
    happyPoly (fun i => treeFreezeCoeff 2 (patMigrated i)) = 0
  rw [happyPoly_explicit, happyPoly_explicit]
  have h0 : patMigrated 0 = midHorizon := by simp [patMigrated]
  have h1 : patMigrated 1 = midHorizon := by simp [patMigrated]
  have h2 : patMigrated 2 = midTick := by simp [patMigrated]
  have h3 : patMigrated 3 = midTick := by simp [patMigrated]
  have h4 : patMigrated 4 = midTick := by simp [patMigrated]
  rw [h0, h1, h2, h3, h4, midHorizon_coeffs.1, midHorizon_coeffs.2,
    midTick_coeffs.1, midTick_coeffs.2]
  norm_num

/-- **125-Clock Simultaneous Three-Zone Radial Stratification.**
From the *single* common 3-layer (125-clock) boundary freeze tree `pat3Zone`:
- Outer rind (`r = 2`, subtree `pat3Zone 0 0`): exact coherent freeze `conjMap 1`.
- Stretched horizon (`r = 1`, subtree `pat3Zone 0`): strictly mixed non-pure channel
  `(1/4) • conjMap cliffordK + (3/4) • depolChannel Bool`.
- Deep bulk core (`r = 0`, root `pat3Zone`): exact coherent tick `conjMap cliffordK`.
All three preserve `I / 2` and are pairwise distinct at both the channel and Choi-state levels. -/
theorem radial125_simultaneous_three_zones :
    let Φ_rind := happyTreeChannel 1 (pat3Zone 0 0)
    let Φ_hor := happyTreeChannel 2 (pat3Zone 0)
    let Φ_core := happyTreeChannel 3 pat3Zone
    Φ_rind = conjMap (1 : Matrix Bool Bool ℂ) ∧
    Φ_hor = (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool ∧
    Φ_core = conjMap cliffordK ∧
    Φ_rind (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    Φ_hor (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    Φ_core (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    ¬ IsPure (choiState Φ_hor (isChannel_happyTreeChannel 2 (pat3Zone 0))) ∧
    Φ_rind ≠ Φ_hor ∧ Φ_core ≠ Φ_hor ∧ Φ_rind ≠ Φ_core ∧
    choiState Φ_rind (isChannel_happyTreeChannel 1 (pat3Zone 0 0)) ≠
      choiState Φ_hor (isChannel_happyTreeChannel 2 (pat3Zone 0)) ∧
    choiState Φ_core (isChannel_happyTreeChannel 3 pat3Zone) ≠
      choiState Φ_hor (isChannel_happyTreeChannel 2 (pat3Zone 0)) ∧
    choiState Φ_rind (isChannel_happyTreeChannel 1 (pat3Zone 0 0)) ≠
      choiState Φ_core (isChannel_happyTreeChannel 3 pat3Zone) := by
  have hsub0 : pat3Zone 0 = midHorizon := by simp [pat3Zone]
  have hsub00 : pat3Zone 0 0 = outerFreeze := by simp [pat3Zone, midHorizon]
  have hrind : happyTreeChannel 1 (pat3Zone 0 0) = conjMap (1 : Matrix Bool Bool ℂ) := by
    rw [hsub00, happyTreeChannel_exact, outerFreeze_coeffs.1, outerFreeze_coeffs.2]
    simp [simplexChan]
  have hhor_simp : happyTreeChannel 2 (pat3Zone 0) = simplexChan (1 / 4) 0 := by
    rw [hsub0, happyTreeChannel_exact, midHorizon_coeffs.1, midHorizon_coeffs.2]
  have hhor : happyTreeChannel 2 (pat3Zone 0) =
      (1 / 4 : ℂ) • conjMap cliffordK + (3 / 4 : ℂ) • depolChannel Bool := by
    rw [hhor_simp]
    simp only [simplexChan, Complex.ofReal_zero, zero_smul, add_zero, sub_zero]
    have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
    have h34 : ((1 - 1 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by norm_num
    rw [h14, h34]
  have hcore : happyTreeChannel 3 pat3Zone = conjMap cliffordK := by
    rw [happyTreeChannel_exact, pat3Zone_coeffs.1, pat3Zone_coeffs.2]
    simp [simplexChan]
  have hhor_not_pure :
      ¬ IsPure (choiState (happyTreeChannel 2 (pat3Zone 0))
        (isChannel_happyTreeChannel 2 (pat3Zone 0))) := by
    have hchoi_eq :
        choiState (happyTreeChannel 2 (pat3Zone 0)) (isChannel_happyTreeChannel 2 (pat3Zone 0)) =
          choiState (simplexChan (1 / 4) 0)
            (isChannel_simplexChan (1 / 4) 0 (by norm_num) le_rfl (by norm_num)) :=
      (choiState_eq_iff _ _).mpr hhor_simp
    rw [hchoi_eq]
    exact simplexChan_zero_right_choi_not_pure (1 / 4) (by norm_num) (by norm_num)
  have hsep := three_zone_channel_separation cliffordK cliffordK_unitary cliffordK_nontrivial'
    (happyTreeChannel 2 (pat3Zone 0)) (isChannel_happyTreeChannel 2 (pat3Zone 0)) hhor_not_pure
  have hchoi_rind :
      choiState (happyTreeChannel 1 (pat3Zone 0 0)) (isChannel_happyTreeChannel 1 (pat3Zone 0 0)) =
        choiState (conjMap (1 : Matrix Bool Bool ℂ)) (isChannel_conjMap_of_isometry 1 (by simp)) :=
    (choiState_eq_iff _ _).mpr hrind
  have hchoi_core :
      choiState (happyTreeChannel 3 pat3Zone) (isChannel_happyTreeChannel 3 pat3Zone) =
        choiState (conjMap cliffordK) (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) :=
    (choiState_eq_iff _ _).mpr hcore
  dsimp only
  refine ⟨hrind, hhor, hcore,
    happyTreeChannel_preserves_uniform 1 (pat3Zone 0 0),
    happyTreeChannel_preserves_uniform 2 (pat3Zone 0),
    happyTreeChannel_preserves_uniform 3 pat3Zone,
    hhor_not_pure, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrind]; exact hsep.1
  · rw [hcore]; exact hsep.2.1
  · rw [hrind, hcore]; exact hsep.2.2.1
  · rw [hchoi_rind]; exact hsep.2.2.2.1
  · rw [hchoi_core]; exact hsep.2.2.2.2.1
  · rw [hchoi_rind, hchoi_core]; exact hsep.2.2.2.2.2

/-- **125-Clock Inward Horizon Migration.**
Freezing a second outer sector (`patMigrated`, 16 frozen clocks out of 125) pulls the stretched
horizon all the way into the deep bulk core `r = 0`, producing the exact strictly mixed channel
`(37/64) • conjMap cliffordK + (27/64) • depolChannel Bool` with non-pure Choi state,
distinct from both coherent freeze `conjMap 1` and coherent tick `conjMap cliffordK`. -/
theorem radial125_horizon_migration :
    let Φ_mig := happyTreeChannel 3 patMigrated
    Φ_mig = (37 / 64 : ℂ) • conjMap cliffordK + (27 / 64 : ℂ) • depolChannel Bool ∧
    Φ_mig (Density.uniform Bool).val = (Density.uniform Bool).val ∧
    ¬ IsPure (choiState Φ_mig (isChannel_happyTreeChannel 3 patMigrated)) ∧
    conjMap (1 : Matrix Bool Bool ℂ) ≠ Φ_mig ∧
    conjMap cliffordK ≠ Φ_mig ∧
    choiState (conjMap (1 : Matrix Bool Bool ℂ)) (isChannel_conjMap_of_isometry 1 (by simp)) ≠
      choiState Φ_mig (isChannel_happyTreeChannel 3 patMigrated) ∧
    choiState (conjMap cliffordK) (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) ≠
      choiState Φ_mig (isChannel_happyTreeChannel 3 patMigrated) := by
  have hmig_simp : happyTreeChannel 3 patMigrated = simplexChan (37 / 64) 0 := by
    rw [happyTreeChannel_exact, patMigrated_coeffs.1, patMigrated_coeffs.2]
  have hmig : happyTreeChannel 3 patMigrated =
      (37 / 64 : ℂ) • conjMap cliffordK + (27 / 64 : ℂ) • depolChannel Bool := by
    rw [hmig_simp]
    simp only [simplexChan, Complex.ofReal_zero, zero_smul, add_zero, sub_zero]
    have h37 : ((37 / 64 : ℝ) : ℂ) = (37 / 64 : ℂ) := by norm_num
    have h27 : ((1 - 37 / 64 : ℝ) : ℂ) = (27 / 64 : ℂ) := by norm_num
    rw [h37, h27]
  have hmig_not_pure :
      ¬ IsPure (choiState (happyTreeChannel 3 patMigrated)
        (isChannel_happyTreeChannel 3 patMigrated)) := by
    have hchoi_eq :
        choiState (happyTreeChannel 3 patMigrated) (isChannel_happyTreeChannel 3 patMigrated) =
          choiState (simplexChan (37 / 64) 0)
            (isChannel_simplexChan (37 / 64) 0 (by norm_num) le_rfl (by norm_num)) :=
      (choiState_eq_iff _ _).mpr hmig_simp
    rw [hchoi_eq]
    exact simplexChan_zero_right_choi_not_pure (37 / 64) (by norm_num) (by norm_num)
  have hsep := three_zone_channel_separation cliffordK cliffordK_unitary cliffordK_nontrivial'
    (happyTreeChannel 3 patMigrated) (isChannel_happyTreeChannel 3 patMigrated) hmig_not_pure
  exact ⟨hmig, happyTreeChannel_preserves_uniform 3 patMigrated, hmig_not_pure,
    hsep.1, hsep.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1⟩

/-! #### D12 Single-Site Internal-Wire Marginal Theorem for `[[5,1,3]]` -/

/-- Single-qubit reduced matrix on physical site `j : Fin 5` obtained by tracing out the
other four qubits of a 5-qubit operator `σ`. -/
def singleSiteMarginal (j : Fin 5) (σ : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ) :
    Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    ∑ x ∈ (Finset.univ : Finset (Fin 5 → Bool)).filter (fun x => x j = false),
      σ (Function.update x j a) (Function.update x j b)

private theorem trace_singleSite_op_mul (j : Fin 5) (P : Matrix Bool Bool ℂ)
    (σ : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ) :
    (tensorN (fun i => if i = j then P else (1 : Matrix Bool Bool ℂ)) * σ).trace =
      (P * singleSiteMarginal j σ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorN, Matrix.of_apply,
    singleSiteMarginal]
  have hcollapse : ∀ u : Fin 5 → Bool,
      ∑ v : Fin 5 → Bool,
          (∏ i : Fin 5, (if i = j then P else (1 : Matrix Bool Bool ℂ)) (u i) (v i)) * σ v u =
        ∑ b : Bool, P (u j) b * σ (Function.update u j b) u := by
    intro u
    let S := (Finset.univ : Finset Bool).image (fun b => Function.update u j b)
    have hzero : ∀ v : Fin 5 → Bool, v ∉ S →
        (∏ i : Fin 5, (if i = j then P else (1 : Matrix Bool Bool ℂ)) (u i) (v i)) * σ v u = 0 := by
      intro v hv
      have hdiff : ∃ i : Fin 5, i ≠ j ∧ u i ≠ v i := by
        by_contra hall
        push Not at hall
        apply hv
        refine Finset.mem_image.mpr ⟨v j, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, hall i hij]
      obtain ⟨i, hij, hne⟩ := hdiff
      have hprod0 : (∏ k : Fin 5,
          (if k = j then P else (1 : Matrix Bool Bool ℂ)) (u k) (v k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, hne])
      rw [hprod0, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hzero v hv)]
    rw [Finset.sum_image (fun b₁ _ b₂ _ heq => by
      have := congrFun heq j; simpa using this)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij, Matrix.one_apply]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hcollapse]
  let F : Finset (Fin 5 → Bool) := (Finset.univ : Finset (Fin 5 → Bool)).filter (fun x => x j = false)
  let e : (Bool × {x // x ∈ F}) ≃ (Fin 5 → Bool) :=
    { toFun := fun p => Function.update p.2.1 j p.1
      invFun := fun u => (u j, ⟨Function.update u j false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩)
      left_inv := fun ⟨a, ⟨x, hx⟩⟩ => by
        have hxj : x j = false := (Finset.mem_filter.mp hx).2
        refine Prod.ext (by simp) (Subtype.ext ?_)
        funext i
        by_cases hij : i = j
        · subst hij; simp [hxj]
        · simp [hij]
      right_inv := fun u => by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij] }
  rw [← Fintype.sum_equiv e _ _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  change ∑ x : {x // x ∈ F}, P (e (a, x) j) b * σ (Function.update (e (a, x)) j b) (e (a, x)) =
    ∑ x ∈ F, P a b * σ (Function.update x j b) (Function.update x j a)
  rw [← Finset.sum_coe_sort F (fun x => P a b * σ (Function.update x j b) (Function.update x j a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [e]

/-- **D12 Internal-Wire Marginal Theorem for `[[5,1,3]]`.**
For *every* logical density matrix `ρ : Density Bool` and *every* physical site `j : Fin 5`,
the single-site reduced state of the encoded 5-qubit state `happyV * ρ.val * happyVᴴ` on site `j`
is identically the maximally mixed state `Density.uniform Bool` (`I / 2`). -/
theorem happyV_site_marginal_uniform (ρ : Density Bool) (j : Fin 5) :
    singleSiteMarginal j (happyV * ρ.val * happyVᴴ) = (Density.uniform Bool).val := by
  set M := singleSiteMarginal j (happyV * ρ.val * happyVᴴ)
  have htr_op : ∀ P : Matrix Bool Bool ℂ,
      (P * M).trace =
        ((happyVᴴ * tensorN (fun i => if i = j then P else (1 : Matrix Bool Bool ℂ)) * happyV) *
          ρ.val).trace := fun P => by
    rw [← trace_singleSite_op_mul j P (happyV * ρ.val * happyVᴴ)]
    calc (tensorN (fun i => if i = j then P else 1) * (happyV * ρ.val * happyVᴴ)).trace
        = ((tensorN (fun i => if i = j then P else 1) * happyV * ρ.val) * happyVᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (happyVᴴ * (tensorN (fun i => if i = j then P else 1) * happyV * ρ.val)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((happyVᴴ * tensorN (fun i => if i = j then P else 1) * happyV) * ρ.val).trace := by
            simp only [Matrix.mul_assoc]
  have htr1 : M.trace = 1 := by
    have h := htr_op 1
    have ht1 : tensorN (fun i : Fin 5 => if i = j then (1 : Matrix Bool Bool ℂ) else 1) = 1 := by
      have : (fun i : Fin 5 => if i = j then (1 : Matrix Bool Bool ℂ) else 1) = fun _ => 1 := by
        funext i; split_ifs <;> rfl
      rw [this]; exact tensorN_one (n := 5)
    rw [Matrix.one_mul, ht1, Matrix.mul_one, happyV_isometry, Matrix.one_mul, ρ.trace_eq_one] at h
    exact h
  have hpauli_zero : ∀ r : Fin 3, (pauliMat ⟨r.1 + 1, by omega⟩ * M).trace = 0 := by
    intro r
    rw [htr_op]
    let α : Fin 16 := ⟨1 + 3 * j.1 + r.1, by omega⟩
    have hα_ne : α ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp [α] at this; omega
    have hE0 : happyError 0 = 1 := by
      unfold happyError happyErrIdx pauli5
      simpa [pauliMat] using tensorN_one (n := 5)
    have hEα : happyError α =
        tensorN (fun i => if i = j then pauliMat ⟨r.1 + 1, by omega⟩ else 1) := by
      unfold happyError pauli5
      congr 1; funext i
      unfold happyErrIdx
      have hne0 : α.1 ≠ 0 := by dsimp [α]; omega
      simp only [hne0, ↓reduceIte]
      have hdiv : (α.1 - 1) / 3 = j.1 := by dsimp [α]; omega
      have hmod : (α.1 - 1) % 3 = r.1 := by dsimp [α]; omega
      by_cases hij : i = j
      · subst hij; simp [hdiv, hmod]
      · have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hdiv, hval, pauliMat]
    have hkl := happy_knill_laflamme 0 α
    rw [hE0, Matrix.conjTranspose_one, Matrix.one_mul, hEα] at hkl
    simp only [Ne.symm hα_ne, ↓reduceIte] at hkl
    rw [hkl, Matrix.zero_mul, Matrix.trace_zero]
  have hX := hpauli_zero 0
  have hY := hpauli_zero 1
  have hZ := hpauli_zero 2
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    pauliMat, pauliX, pauliY, pauliZ] at htr1 hX hY hZ
  have hff_tt : M false false + M true true = 1 := by linear_combination htr1
  have hff_sub : M false false - M true true = 0 := by linear_combination hZ
  have htf_add : M true false + M false true = 0 := by linear_combination hX
  have htf_sub : Complex.I * (M true false - M false true) = 0 := by linear_combination -hY
  have htf_sub0 : M true false - M false true = 0 :=
    (mul_eq_zero.mp htf_sub).resolve_left Complex.I_ne_zero
  have hff : M false false = 1 / 2 := by linear_combination (hff_tt + hff_sub) / 2
  have htt : M true true = 1 / 2 := by linear_combination (hff_tt - hff_sub) / 2
  have htf : M true false = 0 := by linear_combination (htf_add + htf_sub0) / 2
  have hft : M false true = 0 := by linear_combination (htf_add - htf_sub0) / 2
  ext a b
  simp only [Density.uniform_val, Fintype.card_bool, Nat.cast_ofNat, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  cases a <;> cases b <;> simp [hff, htt, htf, hft, div_eq_mul_inv]

end RadialTree

/-! ### Section 3: Exact Infinite-Depth RG Phase Diagram (`happyRG` vs. `maj5RG`) -/

section RGPhaseDiagram

/-- Exact homogeneous `[[5,1,3]]` HaPPY RG polynomial `x ↦ (5/2) x³ - (3/2) x⁵`. -/
noncomputable def happyRG (x : ℝ) : ℝ := (5 / 2 : ℝ) * x ^ 3 - (3 / 2 : ℝ) * x ^ 5

/-- Exact homogeneous 5-clock classical majority RG polynomial `x ↦ x³(10 - 15x + 6x²)`. -/
noncomputable def maj5RG (x : ℝ) : ℝ := x ^ 3 * (10 - 15 * x + 6 * x ^ 2)

/-- Exact unstable critical threshold `x_* = √(2/3)` of the `[[5,1,3]]` HaPPY RG flow. -/
noncomputable def happyCritical : ℝ := Real.sqrt (2 / 3)

/-- On homogeneous inputs `fun _ => x`, the 5-linear `[[5,1,3]]` HaPPY polynomial collapses
identically to `happyRG x = (5/2) x³ - (3/2) x⁵`. -/
theorem happyPoly_const (x : ℝ) : happyPoly (fun _ => x) = happyRG x := by
  rw [happyPoly_explicit, happyRG]
  ring

/-- One homogeneous step on the boundary mixture `simplexChan (1 - p) p`.
General homogeneous simplex closure follows from `happyBulkStep_cone_closed` and `happyPoly_const`. -/
theorem happyBulkStep_homogeneous (p : ℝ) :
    happyBulkStep (fun _ => simplexChan (1 - p) p) =
      simplexChan (happyRG (1 - p)) (happyRG p) := by
  rw [happyBulkStep_cone_closed, happyPoly_const, happyPoly_const]

/-! #### Reusable 1D Monotone-Map Iteration Convergence Helpers -/

private theorem tendsto_iterate_zero_of_lt {f : ℝ → ℝ}
    (hcont : Continuous f)
    (hmono : MonotoneOn f (Set.Icc 0 1))
    (h0 : f 0 = 0) {c : ℝ} (hc1 : c ≤ 1)
    (hlt : ∀ x, 0 < x → x < c → f x < x)
    {x : ℝ} (hx0 : 0 ≤ x) (hxc : x < c) :
    Filter.Tendsto (fun n => f^[n] x) Filter.atTop (nhds 0) := by
  have hmem : ∀ n : ℕ, 0 ≤ f^[n] x ∧ f^[n] x ≤ x := by
    intro n
    induction n with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hfn1 : f^[n] x ≤ 1 := le_trans ih.2 (le_of_lt (lt_of_lt_of_le hxc hc1))
      have hge0 : 0 ≤ f (f^[n] x) := by
        rw [← h0]
        exact hmono ⟨le_rfl, zero_le_one⟩ ⟨ih.1, hfn1⟩ ih.1
      have hle : f (f^[n] x) ≤ f^[n] x := by
        rcases eq_or_lt_of_le ih.1 with hzero | hpos
        · rw [← hzero, h0]
        · exact le_of_lt (hlt _ hpos (lt_of_le_of_lt ih.2 hxc))
      exact ⟨hge0, le_trans hle ih.2⟩
  have hanti : Antitone (fun n => f^[n] x) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [Function.iterate_succ_apply']
    have hn := hmem n
    rcases eq_or_lt_of_le hn.1 with hzero | hpos
    · rw [← hzero, h0]
    · exact le_of_lt (hlt _ hpos (lt_of_le_of_lt hn.2 hxc))
  have hbdd : BddBelow (Set.range fun n => f^[n] x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  have hlim : Filter.Tendsto (fun n => f^[n] x) Filter.atTop (nhds (⨅ n, f^[n] x)) :=
    tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, f^[n] x
  have hL0 : 0 ≤ L := le_ciInf fun n => (hmem n).1
  have hLx : L ≤ x := ciInf_le hbdd 0
  have hL_fix : f L = L := by
    have h1 : Filter.Tendsto (fun n => f (f^[n] x)) Filter.atTop (nhds (f L)) :=
      (hcont.tendsto L).comp hlim
    have h2 : Filter.Tendsto (fun n => f (f^[n] x)) Filter.atTop (nhds L) := by
      have hshift : (fun n => f (f^[n] x)) = fun n => f^[n + 1] x := by
        funext n; exact (Function.iterate_succ_apply' f n x).symm
      rw [hshift]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
    exact tendsto_nhds_unique h1 h2
  have hL_eq0 : L = 0 := by
    rcases eq_or_lt_of_le hL0 with h0' | hpos
    · exact h0'.symm
    · exact absurd hL_fix (ne_of_lt (hlt L hpos (lt_of_le_of_lt hLx hxc)))
  rwa [hL_eq0] at hlim

private theorem tendsto_iterate_one_of_gt {f : ℝ → ℝ}
    (hcont : Continuous f)
    (hmono : MonotoneOn f (Set.Icc 0 1))
    (h1 : f 1 = 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hgt : ∀ x, c < x → x < 1 → x < f x)
    {x : ℝ} (hcx : c < x) (hx1 : x ≤ 1) :
    Filter.Tendsto (fun n => f^[n] x) Filter.atTop (nhds 1) := by
  have hmem : ∀ n : ℕ, x ≤ f^[n] x ∧ f^[n] x ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hx1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hfn0 : 0 ≤ f^[n] x := le_trans (le_of_lt (lt_of_le_of_lt hc0 hcx)) ih.1
      have hle1 : f (f^[n] x) ≤ 1 := by
        rw [← h1]
        exact hmono ⟨hfn0, ih.2⟩ ⟨zero_le_one, le_rfl⟩ ih.2
      have hge : f^[n] x ≤ f (f^[n] x) := by
        rcases eq_or_lt_of_le ih.2 with hone | hlt1
        · rw [hone, h1]
        · exact le_of_lt (hgt _ (lt_of_lt_of_le hcx ih.1) hlt1)
      exact ⟨le_trans ih.1 hge, hle1⟩
  have hinc : Monotone (fun n => f^[n] x) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    have hn := hmem n
    rcases eq_or_lt_of_le hn.2 with hone | hlt1
    · rw [hone, h1]
    · exact le_of_lt (hgt _ (lt_of_lt_of_le hcx hn.1) hlt1)
  have hbdd : BddAbove (Set.range fun n => f^[n] x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hlim : Filter.Tendsto (fun n => f^[n] x) Filter.atTop (nhds (⨆ n, f^[n] x)) :=
    tendsto_atTop_ciSup hinc hbdd
  set L := ⨆ n, f^[n] x
  have hL1 : L ≤ 1 := ciSup_le fun n => (hmem n).2
  have hxL : x ≤ L := le_ciSup hbdd 0
  have hL_fix : f L = L := by
    have h1' : Filter.Tendsto (fun n => f (f^[n] x)) Filter.atTop (nhds (f L)) :=
      (hcont.tendsto L).comp hlim
    have h2' : Filter.Tendsto (fun n => f (f^[n] x)) Filter.atTop (nhds L) := by
      have hshift : (fun n => f (f^[n] x)) = fun n => f^[n + 1] x := by
        funext n; exact (Function.iterate_succ_apply' f n x).symm
      rw [hshift]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
    exact tendsto_nhds_unique h1' h2'
  have hL_eq1 : L = 1 := by
    rcases eq_or_lt_of_le hL1 with hone | hlt1
    · exact hone
    · exact absurd hL_fix (ne_of_gt (hgt L (lt_of_lt_of_le hcx hxL) hlt1))
  rwa [hL_eq1] at hlim

/-! #### Classical 5-Clock Majority RG: Zero-Width Sharp Cliff at `p_c = 1/2` -/

private theorem maj5RG_continuous : Continuous maj5RG := by
  unfold maj5RG; fun_prop

private theorem maj5RG_monotoneOn : MonotoneOn maj5RG (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have ha : 0 ≤ x := hx.1
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hc : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hdiff : maj5RG y - maj5RG x =
      30 * x ^ 2 * (y - x) * (1 - y) ^ 2 +
      30 * x ^ 2 * (y - x) ^ 2 * (1 - y) +
      10 * x ^ 2 * (y - x) ^ 3 +
      30 * x * (y - x) ^ 2 * (1 - y) ^ 2 +
      20 * x * (y - x) ^ 3 * (1 - y) +
      5 * x * (y - x) ^ 4 +
      10 * (y - x) ^ 3 * (1 - y) ^ 2 +
      5 * (y - x) ^ 4 * (1 - y) +
      (y - x) ^ 5 := by
    unfold maj5RG; ring
  have hnonneg : 0 ≤ maj5RG y - maj5RG x := by
    rw [hdiff]; positivity
  linarith

/-- **Classical 5-Clock Majority RG Sharp Cliff.**
Under 5-ary classical majority voting (`maj5RG x = x³(10 - 15x + 6x²)`):
1. Fixed points are `0`, `1/2`, and `1`, with exact conservation `maj5RG (1 - p) + maj5RG p = 1`
   (zero depolarizing gap at *every* depth).
2. For every `p ∈ [0, 1/2)`, `maj5RG^[L] p → 0` and `maj5RG^[L] (1 - p) → 1`.
3. For every `p ∈ (1/2, 1]`, `maj5RG^[L] p → 1` and `maj5RG^[L] (1 - p) → 0`. -/
theorem maj5RG_sharp_cliff :
    (maj5RG 0 = 0 ∧ maj5RG (1 / 2) = 1 / 2 ∧ maj5RG 1 = 1) ∧
    (∀ p : ℝ, maj5RG (1 - p) + maj5RG p = 1) ∧
    (∀ p : ℝ, 0 ≤ p → p < 1 / 2 →
      Filter.Tendsto (fun L => maj5RG^[L] p) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L => maj5RG^[L] (1 - p)) Filter.atTop (nhds 1)) ∧
    (∀ p : ℝ, 1 / 2 < p → p ≤ 1 →
      Filter.Tendsto (fun L => maj5RG^[L] p) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun L => maj5RG^[L] (1 - p)) Filter.atTop (nhds 0)) := by
  have hfix : maj5RG 0 = 0 ∧ maj5RG (1 / 2) = 1 / 2 ∧ maj5RG 1 = 1 := by
    unfold maj5RG; norm_num
  have hcons : ∀ p : ℝ, maj5RG (1 - p) + maj5RG p = 1 := fun p => by
    unfold maj5RG; ring
  have hfac : ∀ x : ℝ, maj5RG x - x = x * (x - 1) * (2 * x - 1) * (3 * x ^ 2 - 3 * x - 1) :=
    fun x => by unfold maj5RG; ring
  have hneg_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 3 * x ^ 2 - 3 * x - 1 < 0 := fun x hx0 hx1 => by
    have : 3 * x * (x - 1) ≤ 0 := by nlinarith
    linarith
  have hlt : ∀ x : ℝ, 0 < x → x < 1 / 2 → maj5RG x < x := fun x hx0 hx12 => by
    have hq := hneg_quad x (le_of_lt hx0) (by linarith)
    have hp1 : 0 < x * (1 - x) := by nlinarith
    have hp2 : 0 < (1 - 2 * x) * (-(3 * x ^ 2 - 3 * x - 1)) := by nlinarith
    have hprod : maj5RG x - x = -(x * (1 - x)) * ((1 - 2 * x) * (-(3 * x ^ 2 - 3 * x - 1))) := by
      rw [hfac]; ring
    nlinarith
  have hgt : ∀ x : ℝ, 1 / 2 < x → x < 1 → x < maj5RG x := fun x hx12 hx1 => by
    have hq := hneg_quad x (by linarith) (le_of_lt hx1)
    have hp1 : 0 < x * (1 - x) := by nlinarith
    have hp2 : 0 < (2 * x - 1) * (-(3 * x ^ 2 - 3 * x - 1)) := by nlinarith
    have hprod : maj5RG x - x = (x * (1 - x)) * ((2 * x - 1) * (-(3 * x ^ 2 - 3 * x - 1))) := by
      rw [hfac]; ring
    nlinarith
  refine ⟨hfix, hcons, ?_, ?_⟩
  · intro p hp0 hp12
    exact ⟨tendsto_iterate_zero_of_lt maj5RG_continuous maj5RG_monotoneOn hfix.1
        (by norm_num) hlt hp0 hp12,
      tendsto_iterate_one_of_gt maj5RG_continuous maj5RG_monotoneOn hfix.2.2
        (by norm_num) hgt (by linarith) (by linarith)⟩
  · intro p hp12 hp1
    exact ⟨tendsto_iterate_one_of_gt maj5RG_continuous maj5RG_monotoneOn hfix.2.2
        (by norm_num) hgt hp12 hp1,
      tendsto_iterate_zero_of_lt maj5RG_continuous maj5RG_monotoneOn hfix.1
        (by norm_num) hlt (by linarith) (by linarith)⟩

/-! #### Quantum `[[5,1,3]]` HaPPY RG: Critical Point `√(2/3)` & Three Macroscopic Phases -/

private theorem happyRG_continuous : Continuous happyRG := by
  unfold happyRG; fun_prop

private theorem happyRG_monotoneOn : MonotoneOn happyRG (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hx1 : x ≤ 1 := le_trans hxy hy.2
  have hy1 : y ≤ 1 := hy.2
  have h1 : y ^ 4 ≤ y ^ 2 := by
    have : y ^ 2 * (1 - y ^ 2) ≥ 0 := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith
  have h2 : y ^ 3 * x ≤ y * x := by
    have : y * x * (1 - y ^ 2) ≥ 0 := mul_nonneg (mul_nonneg hy0 hx0) (by nlinarith)
    nlinarith
  have h3a : y ^ 2 * x ^ 2 ≤ y * x := by
    have hxy1 : y * x ≤ 1 := by nlinarith
    have : y * x * (1 - y * x) ≥ 0 := mul_nonneg (mul_nonneg hy0 hx0) (by linarith)
    nlinarith
  have h3b : y ^ 2 * x ^ 2 ≤ y ^ 2 := by
    have : y ^ 2 * (1 - x ^ 2) ≥ 0 := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith
  have h4a : y * x ^ 3 ≤ x ^ 2 := by
    have hxy1 : y * x ≤ 1 := by nlinarith
    have : x ^ 2 * (1 - y * x) ≥ 0 := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  have h4b : y * x ^ 3 ≤ y ^ 2 := by
    have hx3 : x ^ 3 ≤ y := by
      have hx3x : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
      linarith
    nlinarith
  have h5 : x ^ 4 ≤ x ^ 2 := by
    have : x ^ 2 * (1 - x ^ 2) ≥ 0 := mul_nonneg (sq_nonneg x) (by nlinarith)
    nlinarith
  have hcore : 0 ≤ 5 * (y ^ 2 + y * x + x ^ 2) -
      3 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) := by linarith
  have hdiff : happyRG y - happyRG x =
      (1 / 2 : ℝ) * (y - x) *
        (5 * (y ^ 2 + y * x + x ^ 2) -
          3 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4)) := by
    unfold happyRG; ring
  have hnonneg : 0 ≤ happyRG y - happyRG x := by
    rw [hdiff]; exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy)) hcore
  linarith

/-- **Exact Unstable Critical Point `x_* = √(2/3)` of the `[[5,1,3]]` HaPPY RG Flow.**
1. `0 < √(2/3) < 1` and `4/5 < √(2/3)` (so the intermediate depolarizing window
   `(1 - √(2/3), √(2/3))` has macroscopic width `2√(2/3) - 1 > 3/5`).
2. `happyRG 0 = 0`, `happyRG (√(2/3)) = √(2/3)`, and `happyRG 1 = 1`.
3. `happyRG` is strictly contractive toward `0` on `(0, √(2/3))` and strictly expansive
   toward `1` on `(√(2/3), 1)`. -/
theorem happyRG_critical_point :
    (0 < happyCritical ∧ happyCritical < 1 ∧ (4 / 5 : ℝ) < happyCritical ∧
      (3 / 5 : ℝ) < 2 * happyCritical - 1) ∧
    (happyRG 0 = 0 ∧ happyRG happyCritical = happyCritical ∧ happyRG 1 = 1) ∧
    (∀ x : ℝ, 0 < x → x < happyCritical → happyRG x < x) ∧
    (∀ x : ℝ, happyCritical < x → x < 1 → x < happyRG x) := by
  have hsq : happyCritical ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hpos : 0 < happyCritical := Real.sqrt_pos.mpr (by norm_num)
  have hlt1 : happyCritical < 1 := by
    have : happyCritical ^ 2 < 1 ^ 2 := by rw [hsq]; norm_num
    nlinarith
  have hgt45 : (4 / 5 : ℝ) < happyCritical := by
    have : (4 / 5 : ℝ) ^ 2 < happyCritical ^ 2 := by rw [hsq]; norm_num
    nlinarith
  have hwidth : (3 / 5 : ℝ) < 2 * happyCritical - 1 := by linarith
  have hfix : happyRG 0 = 0 ∧ happyRG happyCritical = happyCritical ∧ happyRG 1 = 1 := by
    refine ⟨by unfold happyRG; norm_num, ?_, by unfold happyRG; norm_num⟩
    unfold happyRG
    have h3 : happyCritical ^ 3 = (2 / 3 : ℝ) * happyCritical := by
      calc happyCritical ^ 3 = happyCritical ^ 2 * happyCritical := by ring
        _ = (2 / 3 : ℝ) * happyCritical := by rw [hsq]
    have h5 : happyCritical ^ 5 = (4 / 9 : ℝ) * happyCritical := by
      calc happyCritical ^ 5 = happyCritical ^ 2 * happyCritical ^ 2 * happyCritical := by ring
        _ = (4 / 9 : ℝ) * happyCritical := by rw [hsq]; ring
    rw [h3, h5]; ring
  have hfac : ∀ x : ℝ, happyRG x - x = (1 / 2 : ℝ) * x * (1 - x ^ 2) * (3 * x ^ 2 - 2) :=
    fun x => by unfold happyRG; ring
  refine ⟨⟨hpos, hlt1, hgt45, hwidth⟩, hfix, ?_, ?_⟩
  · intro x hx0 hxc
    have hxsq : x ^ 2 < 2 / 3 := by
      have : x ^ 2 < happyCritical ^ 2 := by nlinarith
      rwa [hsq] at this
    have hp1 : 0 < (1 / 2 : ℝ) * x * (1 - x ^ 2) := by nlinarith
    have hp2 : 3 * x ^ 2 - 2 < 0 := by linarith
    rw [← sub_neg, hfac]
    exact mul_neg_of_pos_of_neg hp1 hp2
  · intro x hcx hx1
    have hxsq : 2 / 3 < x ^ 2 := by
      have : happyCritical ^ 2 < x ^ 2 := by nlinarith
      rwa [hsq] at this
    have hp1 : 0 < (1 / 2 : ℝ) * x * (1 - x ^ 2) := by nlinarith
    have hp2 : 0 < 3 * x ^ 2 - 2 := by linarith
    rw [← sub_pos, hfac]
    exact mul_pos hp1 hp2

/-- **Exact Infinite-Depth Phase Diagram of the Homogeneous HaPPY Scalar RG Flow.**
For `p ∈ [0, 1]`, the scalar simplex coefficients
`a_L = happyRG^[L] (1 - p)`, `b_L = happyRG^[L] p`, and `c_L = 1 - a_L - b_L` split into
**three macroscopic thermodynamic phases** separated by `p₁ = 1 - √(2/3)` and `p₂ = √(2/3)`:
1. **Coherent bulk time (`0 ≤ p < 1 - √(2/3)`)**: `a_L → 1`, `b_L → 0`, `c_L → 0`.
2. **Macroscopic stretched-horizon depolarizing phase (`1 - √(2/3) < p < √(2/3)`, width
   `2√(2/3) - 1 > 3/5`)**: `a_L → 0`, `b_L → 0`, `c_L → 1` (contrasting with the zero-width
   classical cliff of `maj5RG_sharp_cliff`).
3. **Frozen bulk (`√(2/3) < p ≤ 1`)**: `a_L → 0`, `b_L → 1`, `c_L → 0`.
4. **Stationary critical boundary (`p = 1 - √(2/3)`)**: `a_L = √(2/3)` for every `L`,
   `b_L → 0`, and `c_L → 1 - √(2/3)`. -/
theorem happyRG_three_thermodynamic_phases :
    -- Macroscopic width of the intermediate stretched-horizon phase
    (3 / 5 : ℝ) < happyCritical - (1 - happyCritical) ∧
    -- Phase I: Coherent bulk time
    (∀ p : ℝ, 0 ≤ p → p < 1 - happyCritical →
      Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p) Filter.atTop (nhds 0)) ∧
    -- Phase II: Macroscopic depolarizing stretched-horizon phase
    (∀ p : ℝ, 1 - happyCritical < p → p < happyCritical →
      Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p) Filter.atTop (nhds 1)) ∧
    -- Phase III: Frozen bulk
    (∀ p : ℝ, happyCritical < p → p ≤ 1 →
      Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p) Filter.atTop (nhds 0)) ∧
    -- Stationary critical boundary
    (let p_c := 1 - happyCritical
     (∀ L : ℕ, happyRG^[L] (1 - p_c) = happyCritical) ∧
     Filter.Tendsto (fun L => happyRG^[L] p_c) Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p_c) - happyRG^[L] p_c) Filter.atTop
       (nhds (1 - happyCritical))) := by
  have hcrit := happyRG_critical_point
  have hc_pos := hcrit.1.1
  have hc_lt1 := hcrit.1.2.1
  have hc_gt45 := hcrit.1.2.2.1
  have hc_width := hcrit.1.2.2.2
  have h0 := hcrit.2.1.1
  have hfix := hcrit.2.1.2.1
  have h1 := hcrit.2.1.2.2
  have hlt := hcrit.2.2.1
  have hgt := hcrit.2.2.2
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hpc
    have ha : Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 1) :=
      tendsto_iterate_one_of_gt happyRG_continuous happyRG_monotoneOn h1
        (le_of_lt hc_pos) hgt (by linarith) (by linarith)
    have hb : Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0) :=
      tendsto_iterate_zero_of_lt happyRG_continuous happyRG_monotoneOn h0
        (le_of_lt hc_lt1) hlt hp0 (by linarith)
    have hc : Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).sub hb
    exact ⟨ha, hb, hc⟩
  · intro p hp1 hp2
    have ha : Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) :=
      tendsto_iterate_zero_of_lt happyRG_continuous happyRG_monotoneOn h0
        (le_of_lt hc_lt1) hlt (by linarith) (by linarith)
    have hb : Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0) :=
      tendsto_iterate_zero_of_lt happyRG_continuous happyRG_monotoneOn h0
        (le_of_lt hc_lt1) hlt (by linarith) hp2
    have hc : Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p)
        Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).sub hb
    exact ⟨ha, hb, hc⟩
  · intro p hcp hp1
    have ha : Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) :=
      tendsto_iterate_zero_of_lt happyRG_continuous happyRG_monotoneOn h0
        (le_of_lt hc_lt1) hlt (by linarith) (by linarith)
    have hb : Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 1) :=
      tendsto_iterate_one_of_gt happyRG_continuous happyRG_monotoneOn h1
        (le_of_lt hc_pos) hgt hcp hp1
    have hc : Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).sub hb
    exact ⟨ha, hb, hc⟩
  · dsimp only
    have h1sub : 1 - (1 - happyCritical) = happyCritical := by ring
    have ha_stat : ∀ L : ℕ, happyRG^[L] (1 - (1 - happyCritical)) = happyCritical := by
      intro L
      rw [h1sub]
      induction L with
      | zero => rfl
      | succ L ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hb : Filter.Tendsto (fun L => happyRG^[L] (1 - happyCritical)) Filter.atTop (nhds 0) :=
      tendsto_iterate_zero_of_lt happyRG_continuous happyRG_monotoneOn h0
        (le_of_lt hc_lt1) hlt (by linarith) (by linarith)
    have hc : Filter.Tendsto
        (fun L => 1 - happyRG^[L] (1 - (1 - happyCritical)) - happyRG^[L] (1 - happyCritical))
        Filter.atTop (nhds (1 - happyCritical)) := by
      simp_rw [ha_stat]
      simpa using (tendsto_const_nhds (x := 1 - happyCritical)).sub hb
    exact ⟨ha_stat, hb, hc⟩

end RGPhaseDiagram

/-! ### Section 4: Independent Bernoulli Boundary-Tree Bridge, Ensemble-Average Limits, and Correlated Control -/

section BernoulliEnsemble

/-- Canonical `DecidableEq` instance on depth-`L` radial boundary trees. -/
instance instDecidableEqBoundaryTree : ∀ L : ℕ, DecidableEq (BoundaryTree L)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | L + 1 =>
    letI := instDecidableEqBoundaryTree L
    inferInstanceAs (DecidableEq (Fin 5 → BoundaryTree L))

/-- Canonical `Fintype` instance on depth-`L` radial boundary trees (`2^(5^L)` patterns). -/
instance instFintypeBoundaryTree : ∀ L : ℕ, Fintype (BoundaryTree L)
  | 0 => inferInstanceAs (Fintype Bool)
  | L + 1 =>
    letI := instFintypeBoundaryTree L
    inferInstanceAs (Fintype (Fin 5 → BoundaryTree L))

/-- Value (`true` = frozen, `false` = active tick) of the leaf at address `addr : Fin L → Fin 5`
in a depth-`L` boundary tree `T`. -/
def leafAt : (L : ℕ) → BoundaryTree L → (Fin L → Fin 5) → Bool
  | 0, b, _ => b
  | L + 1, T, addr => leafAt L (T (addr 0)) (fun k => addr k.succ)

/-- Explicit finite independent Bernoulli(`p`) product weight on a depth-`L` radial boundary tree:
each of the `5^L` leaves is independently frozen (`true`) with weight `p` and ticking (`false`)
with weight `1 - p`. -/
def bernoulliTreeWeight (p : ℝ) : (L : ℕ) → BoundaryTree L → ℝ
  | 0, true => p
  | 0, false => 1 - p
  | L + 1, T => ∏ i : Fin 5, bernoulliTreeWeight p L (T i)

/-- Every independent Bernoulli(`p`) tree weight is nonnegative for `0 ≤ p ≤ 1`. -/
theorem bernoulliTreeWeight_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (L : ℕ) (T : BoundaryTree L), 0 ≤ bernoulliTreeWeight p L T
  | 0, true => hp0
  | 0, false => sub_nonneg.mpr hp1
  | L + 1, T => Finset.prod_nonneg fun i _ => bernoulliTreeWeight_nonneg p hp0 hp1 L (T i)

/-- The independent Bernoulli(`p`) product weights on `BoundaryTree L` sum to `1` at every depth. -/
theorem bernoulliTreeWeight_sum_one (p : ℝ) :
    ∀ L : ℕ, ∑ T : BoundaryTree L, bernoulliTreeWeight p L T = 1
  | 0 => by
    change ∑ b : Bool, (if b then p else 1 - p) = 1
    rw [Fintype.sum_bool]
    simp
  | L + 1 => by
    change ∑ T : Fin 5 → BoundaryTree L, ∏ i : Fin 5, bernoulliTreeWeight p L (T i) = 1
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun _ _ => bernoulliTreeWeight_sum_one p L

/-- Every leaf address `addr : Fin L → Fin 5` has exact one-leaf freeze marginal `p` under
`bernoulliTreeWeight p L`. -/
theorem bernoulliTreeWeight_leaf_marginal (p : ℝ) :
    ∀ (L : ℕ) (addr : Fin L → Fin 5),
      ∑ T : BoundaryTree L, (if leafAt L T addr then bernoulliTreeWeight p L T else 0) = p
  | 0, addr => by
    change ∑ b : Bool, (if b then bernoulliTreeWeight p 0 b else 0) = p
    simp [bernoulliTreeWeight]
  | L + 1, addr => by
    let i₀ : Fin 5 := addr 0
    let rest : Fin L → Fin 5 := fun k => addr k.succ
    change ∑ T : Fin 5 → BoundaryTree L,
        (if leafAt L (T i₀) rest then ∏ i : Fin 5, bernoulliTreeWeight p L (T i) else 0) = p
    let g : Fin 5 → BoundaryTree L → ℝ := fun i t =>
      if i = i₀ then (if leafAt L t rest then bernoulliTreeWeight p L t else 0)
      else bernoulliTreeWeight p L t
    have hterm : ∀ T : Fin 5 → BoundaryTree L,
        (if leafAt L (T i₀) rest then ∏ i : Fin 5, bernoulliTreeWeight p L (T i) else 0) =
          ∏ i : Fin 5, g i (T i) := by
      intro T
      cases hleaf : leafAt L (T i₀) rest
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hleaf])
      · simp only [↓reduceIte]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi; simp [g, hleaf]
        · simp [g, hi]
    refine (Finset.sum_congr rfl fun T _ => hterm T).trans ?_
    rw [← Fintype.prod_sum g]
    rw [Finset.prod_eq_single i₀]
    · simp only [g, ↓reduceIte]
      exact bernoulliTreeWeight_leaf_marginal p L rest
    · intro i _ hi
      simp only [g, hi, ↓reduceIte]
      exact bernoulliTreeWeight_sum_one p L
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Ensemble-averaged bulk channel of a depth-`L` radial HaPPY tree under independent
Bernoulli(`p`) boundary freezes, defined directly as the finite weighted sum of the
deterministic channels `happyTreeChannel L T` over all `T : BoundaryTree L`. -/
noncomputable def iidHappyTreeChannel (p : ℝ) (L : ℕ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  ∑ T : BoundaryTree L, ((bernoulliTreeWeight p L T : ℝ) : ℂ) • happyTreeChannel L T

/-- **Exact Independent-Tree Factorization.**
From product independence of `bernoulliTreeWeight` and 5-linearity of `happyBulkStep`
(`happyBulkStep_sum_smul`), the depth-`(L + 1)` ensemble-averaged tree channel equals one
`happyBulkStep` applied to five identical copies of the depth-`L` ensemble-averaged channel. -/
theorem iidHappyTreeChannel_succ (p : ℝ) (L : ℕ) :
    iidHappyTreeChannel p (L + 1) = happyBulkStep (fun _ => iidHappyTreeChannel p L) := by
  unfold iidHappyTreeChannel
  rw [happyBulkStep_sum_smul (fun _ T => (bernoulliTreeWeight p L T : ℂ))
    (fun _ T => happyTreeChannel L T)]
  change ∑ T : Fin 5 → BoundaryTree L,
      ((∏ i : Fin 5, bernoulliTreeWeight p L (T i) : ℝ) : ℂ) •
        happyBulkStep (fun i => happyTreeChannel L (T i)) = _
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Complex.ofReal_prod]

/-- **Exact Identification of the i.i.d. Random-Tree Ensemble Channel with Scalar RG Iterates.**
At every depth `L : ℕ` and for every `p : ℝ`, the ensemble-averaged channel over independent
Bernoulli(`p`) boundary trees equals `simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)`. -/
theorem iidHappyTreeChannel_eq_simplexChan (p : ℝ) :
    ∀ L : ℕ, iidHappyTreeChannel p L = simplexChan (happyRG^[L] (1 - p)) (happyRG^[L] p)
  | 0 => by
    change ∑ b : Bool, ((bernoulliTreeWeight p 0 b : ℝ) : ℂ) • happyTreeChannel 0 b =
      simplexChan (1 - p) p
    ext X u v
    simp [bernoulliTreeWeight, happyTreeChannel, simplexChan]
    ring
  | L + 1 => by
    rw [iidHappyTreeChannel_succ, iidHappyTreeChannel_eq_simplexChan p L,
      happyBulkStep_cone_closed, happyPoly_const, happyPoly_const]
    simp only [Function.iterate_succ_apply']

/-- The scalar RG iterates `(happyRG^[L] (1 - p), happyRG^[L] p)` remain in the 2-simplex
for all `0 ≤ p ≤ 1` and every depth `L : ℕ`. -/
theorem happyRG_iter_in_simplex (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ L : ℕ, 0 ≤ happyRG^[L] (1 - p) ∧ 0 ≤ happyRG^[L] p ∧
      happyRG^[L] (1 - p) + happyRG^[L] p ≤ 1
  | 0 => by
    simp only [Function.iterate_zero, id_eq]
    exact ⟨by linarith, hp0, by linarith⟩
  | L + 1 => by
    have ih := happyRG_iter_in_simplex p hp0 hp1 L
    simp only [Function.iterate_succ_apply', ← happyPoly_const]
    refine ⟨happyPoly_nonneg _ (fun _ => ih.1) (fun _ => by linarith [ih.2.1, ih.2.2]),
      happyPoly_nonneg _ (fun _ => ih.2.1) (fun _ => by linarith [ih.1, ih.2.2]),
      happyPoly_add_le_one _ _ (fun _ => ih.1) (fun _ => ih.2.1) (fun _ => ih.2.2)⟩

/-- For `0 ≤ p ≤ 1` and every depth `L : ℕ`, the ensemble-averaged random-tree channel
`iidHappyTreeChannel p L` is a lawful `Anamnesis.IsChannel`. -/
theorem isChannel_iidHappyTreeChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    IsChannel (iidHappyTreeChannel p L) := by
  rw [iidHappyTreeChannel_eq_simplexChan p L]
  have h := happyRG_iter_in_simplex p hp0 hp1 L
  exact isChannel_simplexChan _ _ h.1 h.2.1 h.2.2

/-- Every ensemble-averaged random-tree channel preserves `I / 2`. -/
theorem iidHappyTreeChannel_preserves_uniform (p : ℝ) (L : ℕ) :
    iidHappyTreeChannel p L (Density.uniform Bool).val = (Density.uniform Bool).val := by
  rw [iidHappyTreeChannel_eq_simplexChan p L]
  exact simplexChan_preserves_uniform _ _

/-! #### Ensemble-Average Channel & Normalized Choi-Matrix Convergence -/

private theorem tendsto_simplexChan_apply {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds a₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds b₀))
    (X : Matrix Bool Bool ℂ) :
    Filter.Tendsto (fun L => simplexChan (a L) (b L) X) Filter.atTop
      (nhds (simplexChan a₀ b₀ X)) := by
  refine tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => ?_
  have haC : Filter.Tendsto (fun L => (a L : ℂ)) Filter.atTop (nhds (a₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ha
  have hbC : Filter.Tendsto (fun L => (b L : ℂ)) Filter.atTop (nhds (b₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hb
  have hcC : Filter.Tendsto (fun L => ((1 - a L - b L : ℝ) : ℂ)) Filter.atTop
      (nhds ((1 - a₀ - b₀ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ha).sub hb)
  simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact ((haC.mul tendsto_const_nhds).add (hbC.mul tendsto_const_nhds)).add
    (hcC.mul tendsto_const_nhds)

private theorem tendsto_choiState_iid {p a₀ b₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Φ_lim : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ} (hΦ_lim : IsChannel Φ_lim)
    (hlim_eq : Φ_lim = simplexChan a₀ b₀)
    (ha : Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds a₀))
    (hb : Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds b₀)) :
    Filter.Tendsto
      (fun L => (choiState (iidHappyTreeChannel p L)
        (isChannel_iidHappyTreeChannel p hp0 hp1 L)).val)
      Filter.atTop (nhds (choiState Φ_lim hΦ_lim).val) := by
  refine tendsto_pi_nhds.mpr fun ⟨x, y⟩ => tendsto_pi_nhds.mpr fun ⟨x', y'⟩ => ?_
  simp only [choiState_apply, iidHappyTreeChannel_eq_simplexChan, hlim_eq]
  have hpt := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_simplexChan_apply ha hb (unitMat x x')) y) y'
  exact tendsto_const_nhds.mul hpt

/-- **Infinite-Depth Ensemble-Average Channel & Choi Phase Diagram for i.i.d. Random HaPPY Trees.**
For independent Bernoulli(`p`) boundary freezes on depth-`L` trees (`5^L` leaves), the
**ensemble-averaged** bulk channel `iidHappyTreeChannel p L` and its normalized Choi matrix
converge in the canonical finite-dimensional product (entrywise) topology on
`Matrix Bool Bool ℂ` and `Matrix (Bool × Bool) (Bool × Bool) ℂ` across four exact regimes:
1. **Phase I — Coherent bulk time (`0 ≤ p < 1 - √(2/3)`)**: ensemble average converges to
   `conjMap cliffordK` (and its Choi matrix to `choiState (conjMap cliffordK)`).
2. **Phase II — Macroscopic depolarizing stretched-horizon phase (`1 - √(2/3) < p < √(2/3)`,
   width `2√(2/3) - 1 > 3/5`)**: ensemble average converges to `depolChannel Bool` (and its
   Choi matrix to `Density.uniform (Bool × Bool)`).
3. **Phase III — Frozen bulk (`√(2/3) < p ≤ 1`)**: ensemble average converges to `conjMap 1`
   (and its Choi matrix to `choiState (conjMap 1)`).
4. **Stationary critical boundary (`p = 1 - √(2/3)`)**: ensemble average converges to the
   strictly mixed non-pure channel `simplexChan (√(2/3)) 0` (with stationary tick coefficient
   `√(2/3)` at every depth `L`).

Scope: this theorem establishes convergence of the **ensemble average** `iidHappyTreeChannel p L`
over independent boundary trees. No samplewise or almost-sure convergence statement for individual
random realizations `happyTreeChannel L T` is claimed or proved here. -/
theorem iidHappyTreeChannel_three_thermodynamic_phases :
    -- Macroscopic width of the intermediate depolarizing phase
    (3 / 5 : ℝ) < happyCritical - (1 - happyCritical) ∧
    -- Phase I: Coherent bulk time (ensemble average → conjMap cliffordK)
    (∀ (p : ℝ) (hp0 : 0 ≤ p) (hpc : p < 1 - happyCritical),
      have hp1 : p ≤ 1 := by linarith [happyRG_critical_point.1.1]
      (∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => iidHappyTreeChannel p L X) Filter.atTop
          (nhds (conjMap cliffordK X))) ∧
      Filter.Tendsto
        (fun L => (choiState (iidHappyTreeChannel p L)
          (isChannel_iidHappyTreeChannel p hp0 hp1 L)).val)
        Filter.atTop
        (nhds (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val)) ∧
    -- Phase II: Macroscopic depolarizing phase (ensemble average → depolChannel Bool)
    (∀ (p : ℝ) (hp1' : 1 - happyCritical < p) (hp2' : p < happyCritical),
      have hp0 : 0 ≤ p := by linarith [happyRG_critical_point.1.2.1]
      have hp1 : p ≤ 1 := by linarith [happyRG_critical_point.1.2.1]
      (∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => iidHappyTreeChannel p L X) Filter.atTop
          (nhds (depolChannel Bool X))) ∧
      Filter.Tendsto
        (fun L => (choiState (iidHappyTreeChannel p L)
          (isChannel_iidHappyTreeChannel p hp0 hp1 L)).val)
        Filter.atTop
        (nhds (Density.uniform (Bool × Bool)).val)) ∧
    -- Phase III: Frozen bulk (ensemble average → conjMap 1)
    (∀ (p : ℝ) (hcp : happyCritical < p) (hp1 : p ≤ 1),
      have hp0 : 0 ≤ p := by linarith [happyRG_critical_point.1.1]
      (∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => iidHappyTreeChannel p L X) Filter.atTop
          (nhds (conjMap (1 : Matrix Bool Bool ℂ) X))) ∧
      Filter.Tendsto
        (fun L => (choiState (iidHappyTreeChannel p L)
          (isChannel_iidHappyTreeChannel p hp0 hp1 L)).val)
        Filter.atTop
        (nhds (choiState (conjMap (1 : Matrix Bool Bool ℂ))
          (isChannel_conjMap_of_isometry 1 (by simp))).val)) ∧
    -- Stationary critical boundary (ensemble average → non-pure simplexChan √(2/3) 0)
    (let p_c := 1 - happyCritical
     have hp0 : 0 ≤ p_c := by linarith [happyRG_critical_point.1.2.1]
     have hp1 : p_c ≤ 1 := by linarith [happyRG_critical_point.1.1]
     have hch_lim : IsChannel (simplexChan happyCritical 0) :=
       isChannel_simplexChan happyCritical 0 (le_of_lt happyRG_critical_point.1.1) le_rfl
         (by linarith [happyRG_critical_point.1.2.1])
     (∀ L : ℕ, happyRG^[L] (1 - p_c) = happyCritical) ∧
     (∀ X : Matrix Bool Bool ℂ,
       Filter.Tendsto (fun L => iidHappyTreeChannel p_c L X) Filter.atTop
         (nhds (simplexChan happyCritical 0 X))) ∧
     Filter.Tendsto
       (fun L => (choiState (iidHappyTreeChannel p_c L)
         (isChannel_iidHappyTreeChannel p_c hp0 hp1 L)).val)
       Filter.atTop (nhds (choiState (simplexChan happyCritical 0) hch_lim).val) ∧
     ¬ IsPure (choiState (simplexChan happyCritical 0) hch_lim)) := by
  have hph := happyRG_three_thermodynamic_phases
  have hsimpK : conjMap cliffordK = simplexChan 1 0 := by simp [simplexChan]
  have hsimpD : depolChannel Bool = simplexChan 0 0 := by simp [simplexChan]
  have hsimpI : conjMap (1 : Matrix Bool Bool ℂ) = simplexChan 0 1 := by simp [simplexChan]
  refine ⟨hph.1, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hpc
    have hp1 : p ≤ 1 := by linarith [happyRG_critical_point.1.1]
    have ⟨ha, hb, _⟩ := hph.2.1 p hp0 hpc
    refine ⟨fun X => ?_, tendsto_choiState_iid hp0 hp1 _ hsimpK ha hb⟩
    simp_rw [iidHappyTreeChannel_eq_simplexChan, hsimpK]
    exact tendsto_simplexChan_apply ha hb X
  · intro p hp1' hp2'
    have hp0 : 0 ≤ p := by linarith [happyRG_critical_point.1.2.1]
    have hp1 : p ≤ 1 := by linarith [happyRG_critical_point.1.2.1]
    have ⟨ha, hb, _⟩ := hph.2.2.1 p hp1' hp2'
    refine ⟨fun X => ?_, ?_⟩
    · simp_rw [iidHappyTreeChannel_eq_simplexChan, hsimpD]
      exact tendsto_simplexChan_apply ha hb X
    · rw [← choiState_depolChannel Bool]
      exact tendsto_choiState_iid hp0 hp1 (isChannel_depolChannel Bool) hsimpD ha hb
  · intro p hcp hp1
    have hp0 : 0 ≤ p := by linarith [happyRG_critical_point.1.1]
    have ⟨ha, hb, _⟩ := hph.2.2.2.1 p hcp hp1
    refine ⟨fun X => ?_, tendsto_choiState_iid hp0 hp1 _ hsimpI ha hb⟩
    simp_rw [iidHappyTreeChannel_eq_simplexChan, hsimpI]
    exact tendsto_simplexChan_apply ha hb X
  · dsimp only
    have hp0 : 0 ≤ 1 - happyCritical := by linarith [happyRG_critical_point.1.2.1]
    have hp1 : 1 - happyCritical ≤ 1 := by linarith [happyRG_critical_point.1.1]
    have ⟨ha_stat, hb, _⟩ := hph.2.2.2.2
    have ha : Filter.Tendsto (fun L => happyRG^[L] (1 - (1 - happyCritical)))
        Filter.atTop (nhds happyCritical) := by
      simp_rw [ha_stat]
      exact tendsto_const_nhds
    refine ⟨ha_stat, fun X => ?_, tendsto_choiState_iid hp0 hp1 _ rfl ha hb, ?_⟩
    · simp_rw [iidHappyTreeChannel_eq_simplexChan]
      exact tendsto_simplexChan_apply ha hb X
    · exact simplexChan_zero_right_choi_not_pure happyCritical
        (le_of_lt happyRG_critical_point.1.1) happyRG_critical_point.1.2.1

/-! #### Depth-1 `p = 1/2` Specialization, Endpoints, and Correlated-Law Negative Control -/

/-- **Depth-1 `p = 1/2` Specialization & Individual-Realization Contrast.**
Under independent Bernoulli(`1/2`) boundary freezes at depth `1`:
1. The ensemble-averaged channel is exact `simplexChan (17/64) (17/64)` (with depolarizing
   weight `30/64`).
2. Every individual deterministic depth-1 tree `T : BoundaryTree 1` has `treeTickCoeff 1 T`
   in `{0, 1/4, 1}`, hence never equal to the ensemble mean `17/64`. -/
theorem iidHappyTreeChannel_depth1_half :
    iidHappyTreeChannel (1 / 2) 1 = simplexChan (17 / 64) (17 / 64) ∧
    (1 - (17 / 64 : ℝ) - 17 / 64 = 30 / 64) ∧
    (∀ T : BoundaryTree 1,
      (treeTickCoeff 1 T = 0 ∨ treeTickCoeff 1 T = 1 / 4 ∨ treeTickCoeff 1 T = 1) ∧
      treeTickCoeff 1 T ≠ 17 / 64) := by
  have h1 : iidHappyTreeChannel (1 / 2) 1 = simplexChan (17 / 64) (17 / 64) := by
    rw [iidHappyTreeChannel_eq_simplexChan]
    have hval : happyRG (1 / 2) = 17 / 64 := by unfold happyRG; norm_num
    have hsub : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    simp only [Function.iterate_one, hsub, hval]
  refine ⟨h1, by norm_num, fun T => ?_⟩
  have hcases : treeTickCoeff 1 T = 0 ∨ treeTickCoeff 1 T = 1 / 4 ∨ treeTickCoeff 1 T = 1 := by
    change happyPoly (fun i => treeTickCoeff 0 (T i)) = 0 ∨
      happyPoly (fun i => treeTickCoeff 0 (T i)) = 1 / 4 ∨
      happyPoly (fun i => treeTickCoeff 0 (T i)) = 1
    rw [happyPoly_explicit]
    generalize h0 : T 0 = b0
    generalize h1' : T 1 = b1
    generalize h2 : T 2 = b2
    generalize h3 : T 3 = b3
    generalize h4 : T 4 = b4
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      simp [treeTickCoeff]
  refine ⟨hcases, ?_⟩
  rcases hcases with h | h | h <;> (rw [h]; norm_num)

/-- **Exact Endpoint Checks (`p = 0` and `p = 1`) at Every Depth.**
At `p = 0` (all active) the ensemble-averaged channel is identically `conjMap cliffordK`;
at `p = 1` (all frozen) it is identically `conjMap 1`. -/
theorem iidHappyTreeChannel_endpoints (L : ℕ) :
    iidHappyTreeChannel 0 L = conjMap cliffordK ∧
    iidHappyTreeChannel 1 L = conjMap (1 : Matrix Bool Bool ℂ) := by
  have h0 : ∀ n : ℕ, happyRG^[n] 0 = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, happyRG_critical_point.2.1.1]
  have h1 : ∀ n : ℕ, happyRG^[n] 1 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, happyRG_critical_point.2.1.2.2]
  constructor
  · rw [iidHappyTreeChannel_eq_simplexChan, sub_zero, h1 L, h0 L]
    simp [simplexChan]
  · rw [iidHappyTreeChannel_eq_simplexChan, sub_self, h0 L, h1 L]
    simp [simplexChan]

/-- Deterministic depth-`L` tree with all `5^L` leaves actively ticking (`false`). -/
def allTickTree : (L : ℕ) → BoundaryTree L
  | 0 => false
  | L + 1 => fun _ => allTickTree L

/-- Deterministic depth-`L` tree with all `5^L` leaves frozen (`true`). -/
def allFreezeTree : (L : ℕ) → BoundaryTree L
  | 0 => true
  | L + 1 => fun _ => allFreezeTree L

private theorem allTickTree_ne_allFreezeTree : ∀ L : ℕ, allTickTree L ≠ allFreezeTree L
  | 0 => by decide
  | L + 1 => fun h => allTickTree_ne_allFreezeTree L (congrFun h 0)

private theorem leafAt_allTickTree : ∀ (L : ℕ) (addr : Fin L → Fin 5),
    leafAt L (allTickTree L) addr = false
  | 0, _ => rfl
  | L + 1, addr => leafAt_allTickTree L (fun k => addr k.succ)

private theorem leafAt_allFreezeTree : ∀ (L : ℕ) (addr : Fin L → Fin 5),
    leafAt L (allFreezeTree L) addr = true
  | 0, _ => rfl
  | L + 1, addr => leafAt_allFreezeTree L (fun k => addr k.succ)

private theorem happyTreeChannel_allTickTree : ∀ L : ℕ,
    happyTreeChannel L (allTickTree L) = conjMap cliffordK
  | 0 => rfl
  | L + 1 => by
    change happyBulkStep (fun _ => happyTreeChannel L (allTickTree L)) = conjMap cliffordK
    rw [happyTreeChannel_allTickTree L]
    have hsimp : (fun _ : Fin 5 => conjMap cliffordK) = fun _ => simplexChan 1 0 := by
      funext _; simp [simplexChan]
    rw [hsimp, happyBulkStep_cone_closed, happyPoly_const, happyPoly_const,
      happyRG_critical_point.2.1.2.2, happyRG_critical_point.2.1.1]
    simp [simplexChan]

private theorem happyTreeChannel_allFreezeTree : ∀ L : ℕ,
    happyTreeChannel L (allFreezeTree L) = conjMap (1 : Matrix Bool Bool ℂ)
  | 0 => rfl
  | L + 1 => by
    change happyBulkStep (fun _ => happyTreeChannel L (allFreezeTree L)) =
      conjMap (1 : Matrix Bool Bool ℂ)
    rw [happyTreeChannel_allFreezeTree L]
    have hsimp : (fun _ : Fin 5 => conjMap (1 : Matrix Bool Bool ℂ)) = fun _ => simplexChan 0 1 := by
      funext _; simp [simplexChan]
    rw [hsimp, happyBulkStep_cone_closed, happyPoly_const, happyPoly_const,
      happyRG_critical_point.2.1.1, happyRG_critical_point.2.1.2.2]
    simp [simplexChan]

/-- Globally correlated distribution on `BoundaryTree L`: chooses `allFreezeTree L` with weight
`p`, `allTickTree L` with weight `1 - p`, and `0` on all other patterns. -/
def corrTreeWeight (p : ℝ) (L : ℕ) (T : BoundaryTree L) : ℝ :=
  if T = allFreezeTree L then p else if T = allTickTree L then 1 - p else 0

/-- Ensemble-averaged channel under the globally correlated law `corrTreeWeight p L`. -/
noncomputable def corrHappyTreeChannel (p : ℝ) (L : ℕ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  ∑ T : BoundaryTree L, ((corrTreeWeight p L T : ℝ) : ℂ) • happyTreeChannel L T

/-- **Correlated-Law Negative Control (Independence Is Load-Bearing).**
For any `0 ≤ p ≤ 1`, the globally correlated law `corrTreeWeight p L` on `BoundaryTree L`:
1. Is a valid probability distribution (nonnegative weights summing to `1` at every depth `L`).
2. Has the **exact same one-leaf freeze marginal `p`** at every leaf address `addr : Fin L → Fin 5`
   as the independent Bernoulli law `bernoulliTreeWeight p L`.
3. Keeps its ensemble-averaged channel permanently stuck at `simplexChan (1 - p) p` at every
   depth `L` (no RG contraction).
4. At `p = 1/2`, differs from `depolChannel Bool` at every depth `L`, differs from
   `iidHappyTreeChannel (1/2) 1` at depth `1`, and fails to converge to `depolChannel Bool`
   as `L → ∞`. -/
theorem correlatedTree_negative_control (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -- 1. Valid finite probability distribution at every depth
    (∀ (L : ℕ) (T : BoundaryTree L), 0 ≤ corrTreeWeight p L T) ∧
    (∀ L : ℕ, ∑ T : BoundaryTree L, corrTreeWeight p L T = 1) ∧
    -- 2. Identical one-leaf freeze marginal p at every leaf address
    (∀ (L : ℕ) (addr : Fin L → Fin 5),
      ∑ T : BoundaryTree L, (if leafAt L T addr then corrTreeWeight p L T else 0) = p) ∧
    -- 3. Constant averaged channel simplexChan (1 - p) p at every depth L
    (∀ L : ℕ, corrHappyTreeChannel p L = simplexChan (1 - p) p) ∧
    -- 4. Failure of the RG contraction and depolarizing limit at p = 1/2
    ((∀ L : ℕ, corrHappyTreeChannel (1 / 2) L ≠ depolChannel Bool) ∧
     corrHappyTreeChannel (1 / 2) 1 ≠ iidHappyTreeChannel (1 / 2) 1 ∧
     ¬ Filter.Tendsto (fun L => corrHappyTreeChannel (1 / 2) L (unitMat false false))
       Filter.atTop (nhds (depolChannel Bool (unitMat false false)))) := by
  have hnonneg : ∀ (L : ℕ) (T : BoundaryTree L), 0 ≤ corrTreeWeight p L T := fun L T => by
    unfold corrTreeWeight
    split_ifs
    · exact hp0
    · linarith
    · exact le_rfl
  have hsum_two : ∀ {α : Type} [AddCommMonoid α] (L : ℕ) (g : BoundaryTree L → α),
      (∀ T, T ≠ allFreezeTree L → T ≠ allTickTree L → g T = 0) →
      ∑ T : BoundaryTree L, g T = g (allFreezeTree L) + g (allTickTree L) := by
    intro α _ L g hzero
    have hne : allFreezeTree L ≠ allTickTree L := (allTickTree_ne_allFreezeTree L).symm
    let S : Finset (BoundaryTree L) := {allFreezeTree L, allTickTree L}
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_pair hne]
    · intro T _ hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hzero T hnot.1 hnot.2
  have hsum1 : ∀ L : ℕ, ∑ T : BoundaryTree L, corrTreeWeight p L T = 1 := fun L => by
    rw [hsum_two L (corrTreeWeight p L) (fun T h1 h2 => by simp [corrTreeWeight, h1, h2])]
    simp [corrTreeWeight, allTickTree_ne_allFreezeTree L]
  have hmarg : ∀ (L : ℕ) (addr : Fin L → Fin 5),
      ∑ T : BoundaryTree L, (if leafAt L T addr then corrTreeWeight p L T else 0) = p := by
    intro L addr
    rw [hsum_two L (fun T => if leafAt L T addr then corrTreeWeight p L T else 0)
      (fun T h1 h2 => by simp [corrTreeWeight, h1, h2])]
    simp [leafAt_allFreezeTree, leafAt_allTickTree, corrTreeWeight]
  have hconst : ∀ (q : ℝ) (L : ℕ), corrHappyTreeChannel q L = simplexChan (1 - q) q := by
    intro q L
    unfold corrHappyTreeChannel
    rw [hsum_two L (fun T => ((corrTreeWeight q L T : ℝ) : ℂ) • happyTreeChannel L T)
      (fun T h1 h2 => by simp [corrTreeWeight, h1, h2])]
    simp only [corrTreeWeight, ↓reduceIte, allTickTree_ne_allFreezeTree L,
      happyTreeChannel_allFreezeTree, happyTreeChannel_allTickTree]
    ext X u v
    simp [simplexChan]
    ring
  have hff_K : conjMap cliffordK (unitMat false false) false false = (1 / 2 : ℂ) := by
    simp [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cliffordK,
      cliffordKGI, unitMat, giToC]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_inv, h2]
    rw [hsq]
  have hff_I : conjMap (1 : Matrix Bool Bool ℂ) (unitMat false false) false false = 1 := by
    simp [conjMap_apply, unitMat]
  have hff_dep : depolChannel Bool (unitMat false false) false false = (1 / 2 : ℂ) := by
    simp [depolChannel, traceSupplement_apply, Density.uniform_val, unitMat, Matrix.trace,
      Matrix.diag]
  have hff_corr : ∀ L : ℕ,
      corrHappyTreeChannel (1 / 2) L (unitMat false false) false false = (3 / 4 : ℂ) := by
    intro L
    rw [hconst (1 / 2) L]
    simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hff_K, hff_I, hff_dep]
    norm_num
  have hff_iid1 : iidHappyTreeChannel (1 / 2) 1 (unitMat false false) false false =
      (81 / 128 : ℂ) := by
    rw [iidHappyTreeChannel_depth1_half.1]
    simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hff_K, hff_I, hff_dep]
    norm_num
  have hne_dep : ∀ L : ℕ, corrHappyTreeChannel (1 / 2) L ≠ depolChannel Bool := by
    intro L heq
    have hpt := congrFun (congrFun (congrArg (fun Ψ => Ψ (unitMat false false)) heq) false) false
    rw [hff_corr L, hff_dep] at hpt
    norm_num at hpt
  have hne_iid : corrHappyTreeChannel (1 / 2) 1 ≠ iidHappyTreeChannel (1 / 2) 1 := by
    intro heq
    have hpt := congrFun (congrFun (congrArg (fun Ψ => Ψ (unitMat false false)) heq) false) false
    rw [hff_corr 1, hff_iid1] at hpt
    norm_num at hpt
  have hnot_lim : ¬ Filter.Tendsto (fun L => corrHappyTreeChannel (1 / 2) L (unitMat false false))
      Filter.atTop (nhds (depolChannel Bool (unitMat false false))) := by
    intro hlim
    have hpt := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim false) false
    simp_rw [hff_corr, hff_dep] at hpt
    have heq : (3 / 4 : ℂ) = (1 / 2 : ℂ) := tendsto_nhds_unique tendsto_const_nhds hpt
    norm_num at heq
  exact ⟨hnonneg, hsum1, hmarg, hconst p, hne_dep, hne_iid, hnot_lim⟩

end BernoulliEnsemble

end Quantum
end Parallaxis
