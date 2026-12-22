import Anamnesis.Channel
import Anamnesis.State
import Parallaxis.Basic
import Parallaxis.Completion
import Parallaxis.Endogenous
import Parallaxis.General
import Parallaxis.Heyting
import Parallaxis.HeytingDefs
import Parallaxis.Interval
import Parallaxis.QuantumDefs
import Parallaxis.QuantumGap
import Parallaxis.QuantumNoCloning
import Parallaxis.QuantumRadial
import Parallaxis.RepairPrice
import Parallaxis.RepairRing
import Parallaxis.Schism
import Parallaxis.SchismDefs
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

def ringSys {N : ℕ} [NeZero N] {C : Type*} (ν a b : Fin N → Bool) (c : Fin N → C) :
    MSys (Fin N) (Fin N) C :=
  ⟨id, (· + 1), c, a, b, ν⟩

def ringTwist {N : ℕ} [NeZero N] (ν a b : Fin N → Bool) (j : Fin N) : Prop :=
  ((ν (j + 1) ^^ (a (j + 1) ^^ true)) ^^ b j) = false

def ringEquation {N : ℕ} [NeZero N] (ν a b x : Fin N → Bool) (j : Fin N) : Prop :=
  x j = ((ν j ^^ a j ^^ b j) ^^ x (j + 1))

def repeats {α : Type*} (f : ℕ → α) (k : ℕ) : Prop :=
  ∀ i, f (i + k) = f i

noncomputable def countProp (p : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range n, if p i then 1 else 0

def fairTicks {V : Type*} (tick : V → ℕ → Prop) : Prop :=
  ∀ i m, ∃ n ≥ m, tick i n

def oddBlockPeriod (n k : ℕ) : Prop :=
  ∃ (r : ℕ) (t : ℕ → Prop) (w : ℕ → ℕ → Prop),
    n = r * k ∧ repeats t k ∧ repeats w k ∧ fairTicks w ∧ countProp t n % 2 = 1

theorem cycle_repair_optimum_and_period_floor :
    (∀ (N k r : ℕ) [NeZero N], N = r * k →
        ∀ (ν a b : Fin N → Bool) (C : Type) (c : Fin N → C) (W : C → Clock) (x : Fin N → Bool),
          repeats (fun i => ringTwist ν a b (Fin.ofNat N i)) k →
          repeats (fun i n => W (c (Fin.ofNat N i)) n = true) k →
          fairTicks (fun j n => W (c j) n = true) →
          (∃ M, ∀ m ≥ M, ∀ j, (ringSys ν a b c).val W m j = x j) →
          r * (countProp (fun i => ringTwist ν a b (Fin.ofNat N i)) k % 2) ≤
            countProp (fun i => ¬ ringEquation ν a b x (Fin.ofNat N i)) N) ∧
      (∀ (N k r : ℕ) [NeZero N], N = r * k →
        ∀ (ν a b : Fin N → Bool),
          repeats (fun i => ringTwist ν a b (Fin.ofNat N i)) k →
          ∃ (ch : Fin N → Bool) (W : Bool → Clock) (x : Fin N → Bool),
            repeats (fun i n => W (ch (Fin.ofNat N i)) n = true) k ∧
            fairTicks (fun j n => W (ch j) n = true) ∧
            (∃ M, ∀ m ≥ M, ∀ j, (ringSys ν a b ch).val W m j = x j) ∧
            countProp (fun i => ¬ ringEquation ν a b x (Fin.ofNat N i)) N =
              r * (countProp (fun i => ringTwist ν a b (Fin.ofNat N i)) k % 2)) ∧
      (∀ n : ℕ, 0 < n →
        IsLeast {k | 0 < k ∧ oddBlockPeriod n k} (2 ^ n.factorization 2)) := by
  have countProp_eq_count : ∀ (p : ℕ → Prop) (n : ℕ), countProp p n = Repair.Cycle.count p n := by
    intro p n
    classical
    unfold countProp Repair.Cycle.count Repair.Cycle.bit
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro N k r _ hN ν a b C c W x htw hw hf ⟨M, hM⟩
    let G : Repair.Graph (Fin N) := ⟨(· + 1), ν, a, b⟩
    have hlim : (G.system c).limit W = x := by
      funext j
      obtain ⟨M', hM'⟩ := (G.system c).eventually_eq_limit_vertex W j
      rw [← hM' (max M M') (le_max_right _ _)]
      exact hM (max M M') (le_max_left _ _) j
    have hlow := Repair.Cycle.ring_lower G (fun _ => rfl) c W hN htw hw hf
    rw [hlim] at hlow
    rw [countProp_eq_count, countProp_eq_count]
    exact hlow
  · intro N k r _ hN ν a b htw
    let G : Repair.Graph (Fin N) := ⟨(· + 1), ν, a, b⟩
    obtain ⟨ch, hw, hf, _, hopt⟩ := Repair.Cycle.ring_optimum G (fun _ => rfl) hN htw
    refine ⟨ch, Repair.Cycle.clocks k, (G.system ch).limit (Repair.Cycle.clocks k),
      hw, hf, ?_, ?_⟩
    · exact (G.system ch).eventually_eq_limit (Repair.Cycle.clocks k)
    · rw [countProp_eq_count, countProp_eq_count]
      exact hopt
  · intro n hn
    have hset : {k | 0 < k ∧ oddBlockPeriod n k} = {k | 0 < k ∧ Repair.Cycle.OddBlock n k} := by
      ext k
      simp only [Set.mem_ofPred_eq, oddBlockPeriod, Repair.Cycle.OddBlock, repeats,
        Repair.Cycle.Repeats, fairTicks, Repair.Fair, countProp_eq_count]
    rw [hset]
    exact Repair.Cycle.period_floor hn

def mutualBoxes {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    ℕ → (EA → Bool) × (EB → Bool)
  | 0 => (fun _ => true, fun _ => true)
  | n + 1 =>
    let p := mutualBoxes A outA B outB n
    let vA := A.evalAt p.1
    let vB := B.evalAt p.2
    (fun e => p.1 e && (!vB outB || (vA (A.tgt e) ^^ A.b e)),
     fun e => p.2 e && (!vA outA || (vB (B.tgt e) ^^ B.b e)))

def mutualValA {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VA) : Bool :=
  A.evalAt (mutualBoxes A outA B outB n).1 v

def mutualValB {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VB) : Bool :=
  B.evalAt (mutualBoxes A outA B outB n).2 v

theorem endogenous_mutual_clocking_and_vacuum_immunity :
    (∀ (VA EA VB EB : Type) [Fintype EA] [DecidableEq VA] [Fintype EB] [DecidableEq VB]
        (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB),
        let clockB : Clock := fun n => mutualValB A outA B outB n outB
        ((∃ M, ∀ m ≥ M, clockB m = true) ∧
          (∀ N, ∃ m ≥ N, clockB m = true) ∧
          (∀ v : VA, ∃ M₁ M₂, ∀ m₁ ≥ M₁, ∀ m₂ ≥ M₂,
            mutualValA A outA B outB m₁ v = A.val (fun _ _ => true) m₂ v)) ∨
        (∃ N, (∀ m ≥ N, clockB m = false) ∧
          ∀ n ≥ N, ∀ v : VA,
            mutualValA A outA B outB n v = A.val (fun _ _ => true) (MSys.ticks clockB N) v)) ∧
      (∃ S : MSys Unit Unit Unit,
        let W₁ : Clock := fun n => S.val (fun _ _ => true) n ()
        (∃ M, ∀ m ≥ M, S.val (fun _ _ => true) m () = true) ∧
        (∀ N, ∃ m ≥ N, W₁ m = true) ∧
        (∃ M, ∀ m ≥ M, S.val (fun _ => W₁) m () = true) ∧
        (∀ n, mutualValA S () S () n () = false ∧ mutualValB S () S () n () = false)) ∧
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (S : MSys V E Bool),
        (∀ W₀ W₁ : Clock, ∀ n v,
          S.val (fun b => if b then W₁ else W₀) n v = S.val (fun b => if b then W₁ else W₀) 0 v) ↔
        ((∀ n v, S.val (fun _ _ => true) n v = S.val (fun _ _ => true) 0 v) ∧
         (∀ n v, S.val (fun b => if b then (fun m => decide (m ≠ 0)) else fun _ => true) n v =
           S.val (fun b => if b then (fun m => decide (m ≠ 0)) else fun _ => true) 0 v) ∧
         (∀ n v, S.val (fun b => if b then (fun _ => true) else fun m => decide (m ≠ 0)) n v =
           S.val (fun b => if b then (fun _ => true) else fun m => decide (m ≠ 0)) 0 v))) := by
  have mutualBoxes_eq_lib : ∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
      [Fintype EB] [DecidableEq VB]
      (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ),
      mutualBoxes A outA B outB n = Parallaxis.mutualBoxes A outA B outB n := by
    intro VA EA VB EB _ _ _ _ A outA B outB n
    induction n with
    | zero => rfl
    | succ n ih => simp only [mutualBoxes, Parallaxis.mutualBoxes, ih]
  have mutualValA_eq_lib : ∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
      [Fintype EB] [DecidableEq VB]
      (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ) (v : VA),
      mutualValA A outA B outB n v = Parallaxis.mutualValA A outA B outB n v := by
    intro VA EA VB EB _ _ _ _ A outA B outB n v
    simp only [mutualValA, Parallaxis.mutualValA, mutualBoxes_eq_lib]
  have mutualValB_eq_lib : ∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
      [Fintype EB] [DecidableEq VB]
      (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ) (v : VB),
      mutualValB A outA B outB n v = Parallaxis.mutualValB A outA B outB n v := by
    intro VA EA VB EB _ _ _ _ A outA B outB n v
    simp only [mutualValB, Parallaxis.mutualValB, mutualBoxes_eq_lib]
  have stabM_eq_zero_iff_const : ∀ {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (S : MSys V E C) (W : C → Clock),
      S.stabM W = 0 ↔ ∀ n v, S.val W n v = S.val W 0 v := by
    intro V E C _ _ _ S W
    classical
    constructor
    · intro h0 n v
      have hspec : ∀ m ≥ S.stabM W, ∀ u, S.val W m u = S.limit W u :=
        Nat.find_spec (S.eventually_eq_limit W)
      rw [h0] at hspec
      rw [hspec n (Nat.zero_le _) v, hspec 0 le_rfl v]
    · intro hconst
      obtain ⟨N, hN⟩ := S.eventually_eq_limit W
      apply Nat.eq_zero_of_le_zero
      refine Nat.find_min' (S.eventually_eq_limit W) fun m _ v => ?_
      rw [hconst m v, ← hconst N v, hN N le_rfl v]
  refine ⟨?_, ?_, ?_⟩
  · intro VA EA VB EB _ _ _ _ A outA B outB
    have hclk : (fun n => mutualValB A outA B outB n outB) =
        Parallaxis.clockFromB A outA B outB := by
      funext n; exact mutualValB_eq_lib A outA B outB n outB
    have hdich := Parallaxis.mutual_rigidity_dichotomy A outA B outB
    cases hlimB : B.limit (constClock (Parallaxis.clockFromA A outA B outB)) outB with
    | true =>
      left
      obtain ⟨hinf, hlimA, _⟩ := hdich.1 hlimB
      obtain ⟨MB, hMB⟩ := B.eventually_eq_limit_vertex
        (constClock (Parallaxis.clockFromA A outA B outB)) outB
      refine ⟨⟨MB, fun m hm => ?_⟩, ?_, fun v => ?_⟩
      · rw [hclk]
        change Parallaxis.mutualValB A outA B outB m outB = true
        rw [Parallaxis.mutualValB_eq_val1, MSys.val1, hMB m hm, hlimB]
      · rw [hclk]; exact hinf
      · obtain ⟨M₁, hM₁⟩ := A.eventually_eq_limit_vertex
          (constClock (Parallaxis.clockFromB A outA B outB)) v
        obtain ⟨M₂, hM₂⟩ := A.eventually_eq_limit_vertex (constClock fullClock) v
        refine ⟨M₁, M₂, fun m₁ hm₁ m₂ hm₂ => ?_⟩
        rw [mutualValA_eq_lib, Parallaxis.mutualValA_eq_val1, MSys.val1, hM₁ m₁ hm₁, hlimA v]
        exact (hM₂ m₂ hm₂).symm
    | false =>
      right
      obtain ⟨N, hstop, hfreeze⟩ := hdich.2 hlimB
      refine ⟨N, fun m hm => ?_, fun n hn v => ?_⟩
      · rw [hclk]; exact hstop m hm
      · rw [hclk, mutualValA_eq_lib]
        exact hfreeze n hn v
  · refine ⟨Parallaxis.goedel1Sys, ?_⟩
    obtain ⟨hsolo, hinf, hone, hmut, _, _⟩ := Parallaxis.mutual_starvation_witness
    obtain ⟨M₁, hM₁⟩ := Parallaxis.goedel1Sys.eventually_eq_limit_vertex (constClock fullClock) ()
    obtain ⟨M₂, hM₂⟩ := Parallaxis.goedel1Sys.eventually_eq_limit_vertex
      (constClock (fun n => Parallaxis.goedel1Sys.valBase n ())) ()
    refine ⟨⟨M₁, fun m hm => ?_⟩, hinf, ⟨M₂, fun m hm => ?_⟩, fun n => ?_⟩
    · change Parallaxis.goedel1Sys.val (constClock fullClock) m () = true
      rw [hM₁ m hm, hsolo]
    · change Parallaxis.goedel1Sys.val
        (constClock (fun n => Parallaxis.goedel1Sys.valBase n ())) m () = true
      rw [hM₂ m hm, hone]
    · rw [mutualValA_eq_lib, mutualValB_eq_lib]
      exact hmut n
  · intro V E _ _ _ S
    have htfae := (Parallaxis.vacuumImmune_tfae S).out 1 3
    have hpair : ∀ W₀ W₁ : Clock,
        (fun b : Bool => if b then W₁ else W₀) = pairClock W₀ W₁ := fun W₀ W₁ => by
      funext b; cases b <;> rfl
    have hskip0 : skipClock ({0} : Finset (Fin 3)) = fun m => decide (m ≠ 0) := by
      funext m; simp [skipClock]
    have h0 : bimodalClock (∅ : Finset (Fin 3)) = fun _ _ => true := by
      funext b m; cases b <;> simp [bimodalClock, fullClock, skipClock]
    have h1 : bimodalClock ({0} : Finset (Fin 3)) =
        pairClock (fun _ => true) (fun m => decide (m ≠ 0)) := by
      funext b m; cases b <;> simp [bimodalClock, pairClock, fullClock, hskip0]
    have h2 : pairClock (skipClock ({0} : Finset (Fin 3))) fullClock =
        pairClock (fun m => decide (m ≠ 0)) (fun _ => true) := by
      funext b m; cases b <;> simp [pairClock, fullClock, hskip0]
    simp_rw [hpair, ← stabM_eq_zero_iff_const]
    rw [← h0, ← h1, ← h2]
    exact htfae

theorem quantified_schism_and_heyting_interval_dichotomy :
    (∃ (φ : Schism.QFm) (K₀ K₁ : Clock),
        (∀ N, ∃ m ≥ N, K₀ m = true) ∧
        (∀ N, ∃ m ≥ N, K₁ m = true) ∧
        (∀ m, ¬ (K₀ m = true ∧ K₁ m = true)) ∧
        (∀ m, K₀ m = true → Schism.Holds m φ) ∧
        (∀ m, K₁ m = true → ¬ Schism.Holds m φ)) ∧
      (∀ (W V E : Type) [Fintype E] [DecidableEq V] {N : ℕ} (F : Heyting.HFrame W),
        F.IsFlat → ∀ (S : MSys V E Bool) (c : Fin (N + 1) → W),
        (∀ j : Fin N, F.acc (c j.succ) (c j.castSucc)) →
        ∀ v : V, Heyting.chainChanges F (Heyting.toHSys S) c v ≤ 2) ∧
      (∀ N : ℕ, ∃ (W : Type) (_ : Fintype W) (F : Heyting.HFrame W) (c : Fin (N + 1) → W),
        F.HasRulerLock ∧
        (∀ j : Fin N, F.acc (c j.succ) (c j.castSucc)) ∧
        Heyting.chainChanges F (Heyting.toHSys Heyting.goedelMSys) c () = N) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hEv, hOdd, hDisj, hTrue, hFalse⟩ := Schism.infinite_clock_schism
    exact ⟨Schism.parity, Schism.oddClock, Schism.evenPosClock, hOdd, hEv,
      fun m ⟨h1, h0⟩ => hDisj m ⟨h0, h1⟩, hTrue, hFalse⟩
  · intro W V E _ _ N F hflat S c hchain v
    exact Heyting.flat_heyting_card_chainChanges_le_two F hflat S c hchain v
  · intro N
    obtain ⟨hrl, hchain, _, hchg⟩ := Heyting.sawtooth_shatters_interval_law N
    have hfin : Finite (Heyting.SawtoothWorld N) := by
      refine Finite.of_injective
        (f := fun w : Heyting.SawtoothWorld N =>
          (w.lvl, match w.kind with | .r => (0 : Fin 3) | .a => 1 | .b => 2)) ?_
      rintro ⟨l₁, k₁, _⟩ ⟨l₂, k₂, _⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hk⟩
      cases k₁ <;> cases k₂ <;> simp at hk ⊢
    exact ⟨Heyting.SawtoothWorld N, Fintype.ofFinite _, Heyting.sawtoothFrame N,
      Heyting.sawtoothR N, hrl, hchain, hchg⟩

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
    (∀ frozen : Finset (Fin 5),
        (frozen.card ≤ 1 → Quantum.happyChannel frozen = conjMap Quantum.cliffordK) ∧
        (frozen.card = 2 → Quantum.happyChannel frozen =
          (1 / 4 : ℂ) • conjMap Quantum.cliffordK + (3 / 4 : ℂ) • Quantum.depolChannel Bool) ∧
        (frozen.card = 3 → Quantum.happyChannel frozen =
          (1 / 4 : ℂ) • conjMap (1 : Matrix Bool Bool ℂ) +
            (3 / 4 : ℂ) • Quantum.depolChannel Bool) ∧
        (4 ≤ frozen.card → Quantum.happyChannel frozen = conjMap (1 : Matrix Bool Bool ℂ))) ∧
      (∀ (p : ℝ) (L : ℕ),
        Quantum.iidHappyTreeChannel p L =
          Quantum.simplexChan (Quantum.happyRG^[L] (1 - p)) (Quantum.happyRG^[L] p)) ∧
      ((3 / 5 : ℝ) < 2 * Quantum.happyCritical - 1) ∧
      (∀ p : ℝ, 0 ≤ p → p < 1 - Quantum.happyCritical → ∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => Quantum.iidHappyTreeChannel p L X) Filter.atTop
          (nhds (conjMap Quantum.cliffordK X))) ∧
      (∀ p : ℝ, 1 - Quantum.happyCritical < p → p < Quantum.happyCritical →
        ∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => Quantum.iidHappyTreeChannel p L X) Filter.atTop
          (nhds (Quantum.depolChannel Bool X))) ∧
      (∀ p : ℝ, Quantum.happyCritical < p → p ≤ 1 → ∀ X : Matrix Bool Bool ℂ,
        Filter.Tendsto (fun L => Quantum.iidHappyTreeChannel p L X) Filter.atTop
          (nhds (conjMap (1 : Matrix Bool Bool ℂ) X))) ∧
      (∀ p : ℝ, Quantum.maj5RG (1 - p) + Quantum.maj5RG p = 1) := by
  have hiid := Quantum.iidHappyTreeChannel_three_thermodynamic_phases
  refine ⟨Quantum.happy513_three_phase_channels,
    Quantum.iidHappyTreeChannel_eq_simplexChan,
    Quantum.happyRG_critical_point.1.2.2.2,
    fun p hp0 hp1 X => (hiid.2.1 p hp0 hp1).1 X,
    fun p hp1 hp2 X => (hiid.2.2.1 p hp1 hp2).1 X,
    fun p hp1 hp2 X => (hiid.2.2.2.1 p hp1 hp2).1 X,
    fun p => by unfold Quantum.maj5RG; ring⟩

end Headline
