module

public import Parallaxis.RepairPrice
public import Parallaxis.RepairSystem

/-!
# Optimal letterless schedules on finite cycles

Lift the finite evaluator to periodic sequences, then descend the optimal
two-clock schedule. The cost counts actual erased equations at the limit.
-/

@[expose] public section

namespace Parallaxis.Repair.Cycle

open Parallaxis.Repair.Graph Arith

variable {N k r : ℕ} [NeZero N] {C : Type*}

def word {α : Type*} (f : Fin N → α) (i : ℕ) := f (Fin.ofNat N i)

theorem word_repeats {α : Type*} (f : Fin N → α) : Repeats (word f) N := by
  intro i
  unfold word
  congr 1
  exact Fin.ext (Nat.add_mod_right i N)

theorem step (i : ℕ) : Fin.ofNat N i.succ = Fin.ofNat N i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  exact Nat.add_mod i 1 N

theorem descend {α : Type*} {f : ℕ → α} (hf : Repeats f k) (size : N = r * k) :
    word (fun j : Fin N => f j.val) = f := by
  have laps (m i : ℕ) : f (i + m * k) = f i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]
  funext i
  change f (i % N) = f i
  have e : i % N + (i / N * r) * k = i := by
    rw [mul_assoc, ← size, mul_comm (i / N), Nat.mod_add_div]
  exact (laps (i / N * r) (i % N)).symm.trans (congrArg f e)

variable (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
  (c : Fin N → C) (W : C → Clock)

include ring in
theorem lift_flip (n i : ℕ) :
    flip Nat.succ (word G.twist) (word (ticks c W)) n i ↔
      flip G.next G.twist (ticks c W) n (Fin.ofNat N i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [flip, flip, ih, ih, ring, step]
    rfl

noncomputable def failures (x : Fin N → Bool) :=
  count (word fun j => ¬ G.equation x j) N

include ring in
theorem failures_eq :
    failures G ((G.system c).limit W) = cost (word G.twist) (word (ticks c W)) N := by
  unfold failures cost
  congr 1
  funext i
  simp only [word, G.erased_failure, Broken, dies, lift_flip G ring c W, ring, step]

include ring in
theorem ring_lower (size : N = r * k) (ht : Repeats (word G.twist) k)
    (hw : Repeats (word (ticks c W)) k) (hf : Fair (ticks c W)) :
    r * (count (word G.twist) k % 2) ≤ failures G ((G.system c).limit W) := by
  rw [failures_eq G ring, show cost _ _ N = cost (word G.twist) (word (ticks c W)) (r * k)
    from congrArg (cost _ _) size]
  exact lower ht hw (fun i => hf (Fin.ofNat N i)) r

def clocks (k : ℕ) (b : Bool) := clockOfModal (delayAx k b)

include ring in
/-- Realize the minimum on the original finite graph by assigning a
letterless channel to each edge. A periodic twist word suffices even
when the underlying three sign fields have larger periods. -/
theorem ring_optimum (size : N = r * k) (ht : Repeats (word G.twist) k) :
    ∃ ch : Fin N → Bool,
      Repeats (word (ticks ch (clocks k))) k ∧ Fair (ticks ch (clocks k)) ∧
      Cap (ticks ch (clocks k)) k ∧
      failures G ((G.system ch).limit (clocks k)) = r * (count (word G.twist) k % 2) := by
  obtain ⟨s, hw, _, _, opt⟩ := periodic_optimum ht
  let keep (j : Fin N) := s j.val
  let ch := G.channel keep
  have e : word (ticks ch (clocks k)) = schedule (word G.twist) s k := by
    have e := descend hw size
    refine Eq.trans ?_ e
    unfold ch clocks
    rw [G.channel_ticks]
    funext i n
    simp only [word, schedule, keep, Fin.ofNat_val_eq_self]
  refine ⟨ch, e.symm ▸ hw, ?_, ?_, ?_⟩
  · unfold ch clocks
    rw [G.channel_ticks]
    exact schedule_fair _ _ _
  · unfold ch clocks
    rw [G.channel_ticks]
    exact schedule_cap _ _ _
  · rw [failures_eq G ring, e]
    exact (congrArg (cost (word G.twist) (schedule (word G.twist) s k)) size).trans (opt r).1

open Incomplete Lean4Lean Obj

include ring in
/-- The arithmetic equations remain boxed. The optimal residual measures
the separate unboxed equations evaluated at their arithmetic truth values. -/
theorem arithmetic_optimum (size : N = r * k) (ht : Repeats (word G.twist) k)
    (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables} (hT : TablesFor env T)
    (hdne : Provable env dneS) (hS : HaltsSound env) :
    ∃ (ch : Fin N → Bool) (x : Fin N → Bool),
      Repeats (word (ticks ch (clocks k))) k ∧
      failures G x = r * (count (word G.twist) k % 2) ∧
      ∀ i, let S := G.system ch
           let ax := delayAx k
           let A := arithSol S ax T
           Provable env (A i ↔ₒ (msent S ax i).real T (realEnv A (fun _ => falseS))) ∧
           ((msol S ax (ix i)).tr env T ↔ x i = true) := by
  obtain ⟨ch, hw, _, _, opt⟩ := ring_optimum G ring size ht
  exact ⟨ch, _, hw, opt, fun i =>
    ⟨arith_satisfies_eqs env hwf hext hT hdne _ (delay_letterless k) i,
     arith_tr_iff_limit env hwf hext hT hdne hS _ (delay_letterless k) i⟩⟩

end Parallaxis.Repair.Cycle
