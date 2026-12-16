import Anamnesis.Channel
import Anamnesis.State
import Parallaxis.Basic
import Parallaxis.Completion
import Parallaxis.General
import Parallaxis.Interval
import Parallaxis.QuantumGap
import Parallaxis.QuantumNoCloning
import Parallaxis.QuantumRadial
import Parallaxis.TimeWarp

/-!
# Headline proofs

Proofs of the headline theorems from the `Parallaxis` library.
-/

namespace Headline

open Matrix Parallaxis Anamnesis
open scoped ComplexOrder Kronecker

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
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ _ S W n v
    exact S.val_timeWarp W n v
  · intro V E C _ _ _ S W N v
    exact ⟨S.card_changes_le_two W v N, S.card_activeChanges_le_two_mul W N⟩
  · intro V E C _ _ S W K₀ K₁ h₀ h₁ v
    exact S.infinite_clock_consensus W h₀ h₁ v

def mgBoxesAt {V C : Type} (f : V → (V → C → Bool → Bool) → Bool) (W : C → Clock) :
    ℕ → V → C → Bool → Bool
  | 0 => fun _ _ _ => true
  | n + 1 =>
    let prev := mgBoxesAt f W n
    fun w c b => prev w c b && (!W c n || (f w prev ^^ b))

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
  have hboxes : ∀ {V C : Type} (f : V → (V → C → Bool → Bool) → Bool) (W : C → Clock) (m : ℕ),
      mgBoxesAt f W m = (MGSys.mk f).boxesAt W m := by
    intro V C f W m
    induction m with
    | zero => rfl
    | succ m ih =>
      funext w c b
      simp [mgBoxesAt, MGSys.boxesAt, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro V C _ _ f W N
    have h := (MGSys.mk f).card_activeChanges_le_sharp W N
    unfold MGSys.activeChanges MGSys.val MGSys.sharpBound at h
    convert h using 2
    congr 1
    funext m
    exact propext (by simp only [hboxes])
  · intro n k
    obtain ⟨hinf, hatt⟩ := mgsys_attains_sharp_bound n k
    refine ⟨(sharpMGSys n k).f, sharpClock n k, hinf, fun N hN => ?_⟩
    have h := hatt N hN
    unfold MGSys.activeChanges MGSys.val MGSys.sharpBound at h
    convert h using 2
    congr 1
    funext m
    exact propext (by simp only [hboxes])
  · intro W₀ W₁ h₀ h₁
    have htfae := (parallaxis_tfae h₀ h₁).out 1 2
    have hpair : (fun b : Bool => if b then W₁ else W₀) = pairClock W₀ W₁ := by
      funext b; cases b <;> rfl
    rw [htfae, hpair]
    constructor
    · rintro ⟨nv, ne, S, v, hlim⟩
      obtain ⟨N₁, hN₁⟩ := S.eventually_eq_limit_vertex (pairClock W₀ W₁) v
      obtain ⟨N₂, hN₂⟩ := S.eventually_eq_limit_vertex (fun _ => W₀) v
      refine ⟨nv, ne, S, v, max N₁ N₂, fun n hn => ?_⟩
      rw [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]
      exact hlim
    · rintro ⟨nv, ne, S, v, N, hne⟩
      obtain ⟨N₁, hN₁⟩ := S.eventually_eq_limit_vertex (pairClock W₀ W₁) v
      obtain ⟨N₂, hN₂⟩ := S.eventually_eq_limit_vertex (fun _ => W₀) v
      let M := max N (max N₁ N₂)
      refine ⟨nv, ne, S, v, ?_⟩
      rw [← hN₁ M (le_trans (le_max_left _ _) (le_max_right _ _)),
        ← hN₂ M (le_trans (le_max_right _ _) (le_max_right _ _))]
      exact hne M (le_max_left _ _)

def splitSites {n : ℕ} {ιSite : Type} (S : Finset (Fin n)) :
    (Fin n → ιSite) ≃ ((i : {x : Fin n // x ∈ S}) → ιSite) ×
      ((i : {x : Fin n // x ∉ S}) → ιSite) where
  toFun f := (fun i => f i.1, fun i => f i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := by funext i; by_cases h : i ∈ S <;> simp [h]
  right_inv := fun ⟨g₁, g₂⟩ => by
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [hi]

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
  refine ⟨?_, ?_, ?_⟩
  · intro n d ιLog ιSite _ _ _ _ hLog hd V hV hdec
    refine Quantum.quantum_singleton_from_no_cloning hLog hd V hV fun S hS => ?_
    have hsymm : ∀ p, (Quantum.splitSiteEquiv (ιSite := ιSite) S).symm p = (splitSites S).symm p :=
      fun _ => rfl
    have henc : ∀ r x, Quantum.encodedBellVec V (r, x) =
        ((Real.sqrt (Fintype.card ιLog) : ℝ) : ℂ)⁻¹ * V x r := by
      intro r x
      simp [Quantum.encodedBellVec, Quantum.bellVec, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
    have hEq := hdec S hS
    simpa only [Quantum.DecoupledOnSites, hsymm, henc] using hEq
  · intro n d hd hdn
    have h := unknownGapWidth_eq_zero_iff n d hd hdn
    rwa [unknownGapWidth_eq n d hd hdn, unknownRadius] at h
  · intro n d hd hsing
    have h := (quantum_singleton_forces_gap n d (by omega : 1 ≤ d) hsing).1
    have hdn : d ≤ n := by omega
    rwa [unknownGapWidth_eq n d (by omega) hdn, unknownRadius] at h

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
  have hrg := Quantum.happyRG_three_thermodynamic_phases
  refine ⟨Quantum.happyRG_critical_point.1.2.2.2,
    fun p hp0 hp1 => ⟨(hrg.2.1 p hp0 hp1).1, (hrg.2.1 p hp0 hp1).2.1⟩,
    hrg.2.2.1,
    fun p hp0 hp1 => ⟨(hrg.2.2.2.1 p hp0 hp1).1, (hrg.2.2.2.1 p hp0 hp1).2.1⟩,
    fun p => by dsimp only; ring⟩

end Headline
