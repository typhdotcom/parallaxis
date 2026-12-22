module

public import Anamnesis.Channel
public import Anamnesis.State

/-!
# Quantum Channel and `[[5,1,3]]` HaPPY Radial-Tree Definitions

Pure definitions for single-qubit Pauli operators, the exact 5-qubit `[[5,1,3]]`
HaPPY holographic encoder and syndrome recovery channel, 5-qubit tensor-channel
contraction, arbitrary-depth radial boundary trees, independent Bernoulli(`p`)
tree ensembles, and scalar RG maps.
-/

@[expose] public section

open Matrix Anamnesis
open scoped ComplexOrder Kronecker BigOperators

namespace Parallaxis
namespace Quantum

/-- Matrix unit `E_{i, i'}` with `1` at `(i, i')` and `0` elsewhere. -/
def unitMat {ι : Type} [DecidableEq ι] (i i' : ι) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => if b = i ∧ b' = i' then 1 else 0

/-- Completely depolarizing channel `D(X) = Tr(X) • (|ι|⁻¹ • I)` on `ι`. -/
noncomputable def depolChannel (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  traceSupplement (1 : Matrix ι ι ℂ) (Density.uniform ι).val

/-- Induced logical channel `N_log(σ) = Vᴴ · R(Φ_phys(V σ Vᴴ)) · V` of a block code
with encoder `V`, physical noise/clock channel `Φ_phys`, and recovery channel `R`. -/
def inducedLogicalChannel {ιLog ιPhys : Type} [Fintype ιLog] [Fintype ιPhys]
    (V : Matrix ιPhys ιLog ℂ)
    (R Φ_phys : Matrix ιPhys ιPhys ℂ →ₗ[ℂ] Matrix ιPhys ιPhys ℂ) :
    Matrix ιLog ιLog ℂ →ₗ[ℂ] Matrix ιLog ιLog ℂ :=
  conjMap Vᴴ ∘ₗ R ∘ₗ Φ_phys ∘ₗ conjMap V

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

/-- Transversal clock tick on `n` qubits: `I` on frozen sites, `U` on active sites. -/
def qubitTick {n : ℕ} (U : Matrix Bool Bool ℂ) (frozen : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorN fun i => if i ∈ frozen then 1 else U

/-- Embed `ℤ × ℤ` into `ℂ` as `a.1 + a.2 * i`. -/
def giToC (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

/-- Single-qubit Pauli matrices indexed by `Fin 4` (`0 ↦ I, 1 ↦ X, 2 ↦ Y, 3 ↦ Z`). -/
def pauliMat : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliX
  | ⟨2, _⟩ => pauliY
  | ⟨3, _⟩ => pauliZ

/-- 5-qubit Pauli string operator `⨂_{i : Fin 5} pauliMat (p i)`. -/
def pauli5 (p : Fin 5 → Fin 4) : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  tensorN fun i => pauliMat (p i)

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

/-- Syndrome recovery Kraus operators `K_α = P_code * E_αᴴ` for `[[5,1,3]]`. -/
noncomputable def happyKraus (α : Fin 16) : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  (happyV * happyVᴴ) * (happyError α)ᴴ

/-- Exact 16-Kraus syndrome recovery channel for `[[5,1,3]]`. -/
noncomputable def happyRecovery : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ →ₗ[ℂ]
    Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  ∑ α : Fin 16, conjMap (happyKraus α)

/-- Integer-scaled Clifford gate `√2 · (S H) = [[1, 1], [i, -i]]` on `Bool`. -/
def cliffordKGI (a b : Bool) : ℤ × ℤ :=
  if !a then (1, 0) else if !b then (0, 1) else (0, -1)

/-- The exact production transversal Clifford tick `K = S H = (1/√2) [[1, 1], [i, -i]]`. -/
noncomputable def cliffordK : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun a b => giToC (cliffordKGI a b)

/-- Induced logical bulk channel of the `[[5,1,3]]` HaPPY code on freeze pattern `frozen`. -/
noncomputable def happyChannel (frozen : Finset (Fin 5)) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  inducedLogicalChannel happyV happyRecovery (conjMap (qubitTick cliffordK frozen))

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

/-- One hierarchical bulk contraction step of the `[[5,1,3]]` HaPPY tensor acting on
five arbitrary single-qubit boundary channels `Φ : Fin 5 → (M₂(ℂ) →ₗ M₂(ℂ))`. -/
noncomputable def happyBulkStep
    (Φ : Fin 5 → Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  inducedLogicalChannel happyV happyRecovery (tensorChannel5 Φ)

/-- The 3-channel simplex `a • conjMap K + b • conjMap 1 + (1 - a - b) • depolChannel Bool`. -/
noncomputable def simplexChan (a b : ℝ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  (a : ℂ) • conjMap cliffordK + (b : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) +
    ((1 - a - b : ℝ) : ℂ) • depolChannel Bool

/-- A boundary clock-freeze pattern on a depth-`L` 5-ary radial HaPPY tree (`5^L` boundary clocks).
At depth `0`, `true` denotes a frozen boundary clock (`conjMap 1`) and `false` denotes
an active ticking clock (`conjMap cliffordK`). -/
def BoundaryTree : ℕ → Type
  | 0 => Bool
  | L + 1 => Fin 5 → BoundaryTree L

instance instDecidableEqBoundaryTree : ∀ L : ℕ, DecidableEq (BoundaryTree L)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | L + 1 =>
    letI := instDecidableEqBoundaryTree L
    inferInstanceAs (DecidableEq (Fin 5 → BoundaryTree L))

instance instFintypeBoundaryTree : ∀ L : ℕ, Fintype (BoundaryTree L)
  | 0 => inferInstanceAs (Fintype Bool)
  | L + 1 =>
    letI := instFintypeBoundaryTree L
    inferInstanceAs (Fintype (Fin 5 → BoundaryTree L))

/-- Exact recursive channel of a depth-`L` radial HaPPY tree obtained by iterated
`[[5,1,3]]` tensor-channel contraction (`happyBulkStep`) from the `5^L` boundary leaves. -/
noncomputable def happyTreeChannel : (L : ℕ) → BoundaryTree L →
    (Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ)
  | 0, true => conjMap (1 : Matrix Bool Bool ℂ)
  | 0, false => conjMap cliffordK
  | L + 1, T => happyBulkStep fun i => happyTreeChannel L (T i)

/-- Explicit finite independent Bernoulli(`p`) product weight on a depth-`L` radial boundary tree:
each of the `5^L` leaves is independently frozen (`true`) with weight `p` and ticking (`false`)
with weight `1 - p`. -/
def bernoulliTreeWeight (p : ℝ) : (L : ℕ) → BoundaryTree L → ℝ
  | 0, true => p
  | 0, false => 1 - p
  | L + 1, T => ∏ i : Fin 5, bernoulliTreeWeight p L (T i)

/-- Ensemble-averaged bulk channel of a depth-`L` radial HaPPY tree under independent
Bernoulli(`p`) boundary freezes, defined directly as the finite weighted sum of the
deterministic channels `happyTreeChannel L T` over all `T : BoundaryTree L`. -/
noncomputable def iidHappyTreeChannel (p : ℝ) (L : ℕ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  ∑ T : BoundaryTree L, ((bernoulliTreeWeight p L T : ℝ) : ℂ) • happyTreeChannel L T

/-- Exact homogeneous `[[5,1,3]]` HaPPY radial RG polynomial `x ↦ (5/2) x³ - (3/2) x⁵`. -/
noncomputable def happyRG (x : ℝ) : ℝ := (5 / 2 : ℝ) * x ^ 3 - (3 / 2 : ℝ) * x ^ 5

/-- Exact homogeneous 5-clock classical majority RG polynomial `x ↦ x³(10 - 15x + 6x²)`. -/
noncomputable def maj5RG (x : ℝ) : ℝ := x ^ 3 * (10 - 15 * x + 6 * x ^ 2)

/-- Exact unstable critical threshold `x_* = √(2/3)` of the `[[5,1,3]]` HaPPY RG flow. -/
noncomputable def happyCritical : ℝ := Real.sqrt (2 / 3)

end Quantum
end Parallaxis
