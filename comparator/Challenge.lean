import Anamnesis.Channel
import Anamnesis.State
import Parallaxis.Basic

/-!
# Headline theorems

Independent verification interface for the main theorems of Parallaxis.
-/

namespace Headline

open Matrix Parallaxis Anamnesis
open scoped ComplexOrder Kronecker

/-- Single-clock Time-Warp, multi-clock 2-flip Interval Law, active-change ceiling, and
disjoint infinite-clock consensus for finite conjunctive `MSys`. -/
theorem interval_law_timewarp_and_consensus :
    (∀ (V E : Type) [Fintype E] [DecidableEq V] (S : MSys V E Unit) (W : Clock) (n : ℕ) (v : V),
        S.val (fun _ => W) n v = S.val (fun _ => fun _ => true) (MSys.ticks W n) v) ∧
      (∀ (V E C : Type) [Fintype V] [Fintype E] [DecidableEq V]
          (S : MSys V E C) (W : C → Clock) (N : ℕ) (v : V),
        ((Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v).card ≤ 2 ∧
        ((Finset.range N).filter fun m => ∃ w : V, S.val W (m + 1) w ≠ S.val W m w).card ≤
          2 * Fintype.card V) ∧
      (∀ (V E C : Type) [Fintype E] [DecidableEq V] (S : MSys V E C) (W : C → Clock)
          (K₀ K₁ : Clock),
        (∀ N : ℕ, ∃ m ≥ N, K₀ m = true) → (∀ N : ℕ, ∃ m ≥ N, K₁ m = true) →
        ∀ v : V, ¬ ((∀ m, K₀ m = true → S.val W m v = true) ∧
          (∀ m, K₁ m = true → S.val W m v = false))) := by
  sorry

/-- General multi-clock Boolean `MGSys` evaluator for stating the parameterwise sharp ceiling. -/
def mgBoxesAt {V C : Type} (f : V → (V → C → Bool → Bool) → Bool) (W : C → Clock) :
    ℕ → V → C → Bool → Bool
  | 0 => fun _ _ _ => true
  | n + 1 =>
    let prev := mgBoxesAt f W n
    fun w c b => prev w c b && (!W c n || (f w prev ^^ b))

/-- Exact parameterwise ceiling `if n = 0 then 0 else k * (n + 1)` for arbitrary Boolean
multi-clock systems, attained for every `(n, k) : ℕ × ℕ` on infinite clocks, together with
the synchronization dichotomy for arbitrary infinite clock pairs `(W₀, W₁)`. -/
theorem mgsys_sharp_ceiling_and_sync_dichotomy :
    (∀ (V C : Type) [Fintype V] [Fintype C]
        (f : V → (V → C → Bool → Bool) → Bool) (W : C → Clock) (N : ℕ),
        ((Finset.range N).filter fun m =>
          ∃ v : V, f v (mgBoxesAt f W (m + 1)) ≠ f v (mgBoxesAt f W m)).card ≤
          if Fintype.card V = 0 then 0 else Fintype.card C * (Fintype.card V + 1)) ∧
      (∀ n k : ℕ,
        ∃ (f : Fin n → (Fin n → Fin k → Bool → Bool) → Bool) (W : Fin k → Clock),
          (∀ c : Fin k, ∀ M : ℕ, ∃ m ≥ M, W c m = true) ∧
          ∀ N : ℕ, (if n = 0 then 0 else k * (n + 1)) ≤ N →
            ((Finset.range N).filter fun m =>
              ∃ v : Fin n, f v (mgBoxesAt f W (m + 1)) ≠ f v (mgBoxesAt f W m)).card =
              if n = 0 then 0 else k * (n + 1)) ∧
      (∀ (W₀ W₁ : Clock),
        (∀ M : ℕ, ∃ m ≥ M, W₀ m = true) → (∀ M : ℕ, ∃ m ≥ M, W₁ m = true) →
        (W₀ ≠ W₁ ↔
          ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv) (N : ℕ),
            ∀ n ≥ N, S.val (fun b => if b then W₁ else W₀) n v ≠ S.val (fun _ => W₀) n v)) := by
  sorry

/-- Splitting `Fin n → ιSite` into sites inside `S` and outside `S`. -/
def splitSites {n : ℕ} {ιSite : Type} (S : Finset (Fin n)) :
    (Fin n → ιSite) ≃ ((i : {x : Fin n // x ∈ S}) → ιSite) ×
      ((i : {x : Fin n // x ∉ S}) → ιSite) where
  toFun f := (fun i => f i.1, fun i => f i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := by funext i; by_cases h : i ∈ S <;> simp [h]
  right_inv := fun ⟨g₁, g₂⟩ => by
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [hi]

/-- Operational Quantum Singleton bound derived directly from no-cloning and reference
decoupling, forcing a positive unknown-skew ambiguity gap for every `d ≥ 2`. -/
theorem operational_quantum_singleton_and_gap :
    (∀ (n d : ℕ) (ιLog ιSite : Type) [Fintype ιLog] [DecidableEq ιLog] [Nonempty ιLog]
        [Fintype ιSite] (_ : 2 ≤ Fintype.card ιLog) (_ : 1 ≤ d)
        (V : Matrix (Fin n → ιSite) ιLog ℂ),
        Vᴴ * V = 1 →
        (∀ S : Finset (Fin n), S.card ≤ d - 1 →
          let ψ : ιLog × ((i : {x : Fin n // x ∈ S}) → ιSite) ×
              ((i : {x : Fin n // x ∉ S}) → ιSite) → ℂ :=
            fun p => ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ *
              V ((splitSites S).symm p.2) p.1
          let ρS : Matrix ((i : {x : Fin n // x ∈ S}) → ιSite)
              ((i : {x : Fin n // x ∈ S}) → ιSite) ℂ :=
            Matrix.of fun a a' => ∑ r : ιLog, ∑ b : (i : {x : Fin n // x ∉ S}) → ιSite,
              ψ (r, a, b) * star (ψ (r, a', b))
          Matrix.of (fun (p q : ιLog × ((i : {x : Fin n // x ∈ S}) → ιSite)) =>
              ∑ b : (i : {x : Fin n // x ∉ S}) → ιSite, ψ (p.1, p.2, b) * star (ψ (q.1, q.2, b))) =
            (Density.uniform ιLog).val ⊗ₖ ρS) →
        2 * d - 1 ≤ n) ∧
      (∀ n d : ℕ, 1 ≤ d → d ≤ n →
        (n - 2 * ((d - 1) / 2) - 1 = 0 ↔ d = n ∧ Odd n)) ∧
      (∀ n d : ℕ, 2 ≤ d → 2 * d - 1 ≤ n →
        d - 1 ≤ n - 2 * ((d - 1) / 2) - 1) := by
  sorry

/-- Exact three-phase RG flow of the `[[5,1,3]]` HaPPY radial tree:
`happyRG x = (5/2) x³ - (3/2) x⁵` has unstable critical point `x_* = √(2/3)` opening a
macroscopic depolarizing stretched-horizon phase of width `2√(2/3) - 1 > 3/5`, contrasting
with the zero-width cliff of 5-clock classical majority `x³(10 - 15x + 6x²)`. -/
theorem happy513_rg_three_phases :
    let happyRG : ℝ → ℝ := fun x => (5 / 2 : ℝ) * x ^ 3 - (3 / 2 : ℝ) * x ^ 5
    let maj5RG : ℝ → ℝ := fun x => x ^ 3 * (10 - 15 * x + 6 * x ^ 2)
    let xc : ℝ := Real.sqrt (2 / 3 : ℝ)
    (3 / 5 : ℝ) < 2 * xc - 1 ∧
      (∀ p : ℝ, 0 ≤ p → p < 1 - xc →
        Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0)) ∧
      (∀ p : ℝ, 1 - xc < p → p < xc →
        Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun L => 1 - happyRG^[L] (1 - p) - happyRG^[L] p) Filter.atTop (nhds 1)) ∧
      (∀ p : ℝ, xc < p → p ≤ 1 →
        Filter.Tendsto (fun L => happyRG^[L] (1 - p)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun L => happyRG^[L] p) Filter.atTop (nhds 1)) ∧
      (∀ p : ℝ, maj5RG (1 - p) + maj5RG p = 1) := by
  sorry

end Headline
