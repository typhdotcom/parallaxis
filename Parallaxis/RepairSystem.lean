module

public import Parallaxis.Repair
public import Parallaxis.Arith

/-!
# Two letterless clocks for functional systems

Index the unique outgoing edge by its source. The original channels can be
shared arbitrarily. Compression may reassign the channel on each edge.
-/

@[expose] public section

namespace Parallaxis.Repair

structure Graph (V : Type*) where
  next : V → V
  ν : V → Bool
  a : V → Bool
  b : V → Bool

open scoped Classical

namespace Graph

variable {V C : Type*} (G : Graph V) (c : V → C) (W : C → Clock)

def system : MSys V V C := ⟨id, G.next, c, G.a, G.b, G.ν⟩
def initial (i : V) := G.ν i ^^ (G.a i ^^ true)
def twist (i : V) := (G.initial (G.next i) ^^ G.b i) = false
def sign (i : V) := G.ν i ^^ G.a i ^^ G.b i

/-- The original erased equation, evaluated at any candidate assignment. -/
def equation (x : V → Bool) (i : V) := x i = (G.sign i ^^ x (G.next i))

def ticks (i : V) (n : ℕ) := W (c i) n = true

/-- On a finite graph fairness supplies a common first-tick budget. -/
theorem cap_of_fair [Fintype V] (hf : Fair (ticks c W)) : ∃ D, Cap (ticks c W) D := by
  choose f _ h using fun i => hf i 0
  exact ⟨Finset.univ.sup f, fun i => ⟨f i, Finset.le_sup (Finset.mem_univ i), h i⟩⟩

variable [Fintype V] [DecidableEq V]

theorem eval (x : V → Bool) (i : V) :
    (G.system c).evalAt x i = (G.ν i ^^ (G.a i ^^ x i)) := by
  simp [MSys.evalAt, system]
  cases G.ν i <;> cases G.a i <;> cases x i <;> rfl

theorem bridge (n : ℕ) (i : V) :
    flip G.next G.twist (ticks c W) n i ↔ (G.system c).boxesAt W n i = false := by
  induction n generalizing i with
  | zero => simp [flip, MSys.boxesAt]
  | succ n ih =>
    rw [flip, ih i, ih (G.next i), MSys.boxesAt]
    simp only [eval]
    change _ ↔ ((G.system c).boxesAt W n i && (!W (c i) n ||
      ((G.ν (G.next i) ^^ (G.a (G.next i) ^^ (G.system c).boxesAt W n (G.next i))) ^^ G.b i))) = false
    simp only [twist, initial, ticks]
    generalize (G.system c).boxesAt W n i = p
    generalize (G.system c).boxesAt W n (G.next i) = q
    generalize W (c i) n = y
    generalize G.ν (G.next i) = u
    generalize G.a (G.next i) = a
    generalize G.b i = b
    cases p <;> cases q <;> cases y <;> cases u <;> cases a <;> cases b <;> decide

theorem value (n : ℕ) (i : V) :
    (G.system c).val W n i =
      (G.initial i ^^ decide (flip G.next G.twist (ticks c W) n i)) := by
  rw [MSys.val, eval, bridge]
  unfold initial
  cases (G.system c).boxesAt W n i <;> cases G.ν i <;> cases G.a i <;> simp

theorem final_value (i : V) :
    (G.system c).limit W i =
      (G.initial i ^^ decide (dies G.next G.twist (ticks c W) i)) := by
  obtain ⟨n, hn⟩ := (G.system c).eventually_eq_limit_vertex W i
  by_cases h : dies G.next G.twist (ticks c W) i
  · obtain ⟨m, hm⟩ := h
    rw [← hn (max m n) (le_max_right _ _), G.value,
      decide_eq_true (stays _ _ _ hm (le_max_left m n)), decide_eq_true (show dies _ _ _ _ from ⟨m, hm⟩)]
  · have e : ¬ flip G.next G.twist (ticks c W) n i := fun t => h ⟨n, t⟩
    rw [← hn n le_rfl, G.value, decide_eq_false e, decide_eq_false h]

theorem erased_failure (i : V) :
    ¬ G.equation ((G.system c).limit W) i ↔ Broken G.next G.twist (ticks c W) i := by
  rw [equation, G.final_value, G.final_value, Broken, twist, sign, initial]
  generalize G.initial (G.next i) = x
  generalize dies G.next G.twist (ticks c W) i = p
  generalize dies G.next G.twist (ticks c W) (G.next i) = q
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;>
    cases x <;> cases G.ν i <;> cases G.a i <;> cases G.b i <;> decide

/-- A single box can change at most once. Full-clock provability is
therefore determined by the two endpoint values. -/
theorem base_iff (i : V) :
    (G.system c).Provable W fullClock i ↔
      G.initial i = true ∧ (G.system c).limit W i = true := by
  constructor
  · intro h
    obtain ⟨n, e⟩ := (G.system c).eventually_eq_limit_vertex W i
    rw [← e n le_rfl]
    have hz := h 0 rfl
    rw [G.value, decide_eq_false (show ¬ flip G.next G.twist (ticks c W) 0 i from id), Bool.xor_false] at hz
    exact ⟨hz, h n rfl⟩
  · rintro ⟨a, b⟩ n _
    rw [G.final_value, a] at b
    rw [G.value, a]
    have hn : ¬ flip G.next G.twist (ticks c W) n i := by
      intro h
      rw [decide_eq_true (show dies G.next G.twist (ticks c W) i from ⟨n, h⟩)] at b
      contradiction
    rw [decide_eq_false hn]
    rfl

end Graph

open Incomplete Lean4Lean Obj Arith

/-- The two axioms are top and the negation of the D-fold box of falsity. -/
def delayAx (D : ℕ) : Bool → Modal
  | false => Modal.top
  | true => Modal.neg (Modal.boxBot D)

theorem delay_letterless (D : ℕ) : ∀ c, (delayAx D c).Letterless
  | false => letterless_top
  | true => ⟨letterless_boxBot D, trivial⟩

theorem delay_ticks (D n : ℕ) : clockOfModal (delayAx D true) n = decide (D ≤ n) := by
  simp [clockOfModal, delayAx, Modal.neg, Modal.lvl_imp, Arith.lvl_boxBot]
  by_cases le : D ≤ n
  · simp [le, Nat.not_lt_of_ge le]
  · simp [le, Nat.lt_of_not_ge le]

namespace Graph

variable {V C : Type*} (G : Graph V) (c : V → C) (W : C → Clock)

/-- Channel assignment for the compressed system. -/
noncomputable def channel (s : V → Prop) (i : V) := decide (G.twist i ∧ s i)

theorem channel_ticks (s : V → Prop) (D : ℕ) :
    ticks (G.channel s) (fun b => clockOfModal (delayAx D b)) = schedule G.twist s D := by
  funext i n
  unfold ticks channel schedule
  by_cases h : G.twist i ∧ s i
  · simp [h, delay_ticks]
  · rw [decide_eq_false h]
    exact propext ⟨fun _ x => (h x).elim, fun _ => rfl⟩

noncomputable def compressed : MSys V V Bool :=
  G.system (G.channel (survives G.next G.twist (ticks c W)))

variable [Fintype V] [DecidableEq V] {D : ℕ}

theorem same_limit (hf : Fair (ticks c W)) (hc : Cap (ticks c W) D) (i : V) :
    (G.compressed c W).limit (fun b => clockOfModal (delayAx D b)) i =
    (G.system c).limit W i := by
  unfold compressed
  rw [G.final_value, G.final_value, G.channel_ticks]
  have e := congrFun (realize_survivors (necessary G.next G.twist _ hf hc)) i
  simp only [survives] at e
  rw [not_iff_not.mp (Iff.of_eq e)]

theorem same_base (hf : Fair (ticks c W)) (hc : Cap (ticks c W) D) (i : V) :
    (G.compressed c W).Provable (fun b => clockOfModal (delayAx D b)) fullClock i ↔
    (G.system c).Provable W fullClock i := by
  have e := G.same_limit c W hf hc i
  unfold compressed at *
  rw [G.base_iff, G.base_iff, e]

/-- The compiled modal solution records the earliest possible changes. -/
theorem compressed_trace (hf : Fair (ticks c W)) (hc : Cap (ticks c W) D) (n : ℕ) (i : V) :
    Modal.lvl n (msol (G.compressed c W) (delayAx D) (ix i)) =
    (G.initial i ^^ decide (dies G.next G.twist (ticks c W) i ∧ Near G.next G.twist n i)) := by
  rw [lvl_msol _ (delay_letterless D)]
  unfold compressed
  rw [G.value, G.channel_ticks]
  congr 1
  exact decide_eq_decide.mpr ((compress (next := G.next) (tw := G.twist) _ hf hc).2.2.2 n i)

/-- Re-solve with letterless clocks. The input clock family need not be
definable. The equivalence on the right refers to its semantic observations. -/
theorem arithmetic_compression (hf : Fair (ticks c W)) (hc : Cap (ticks c W) D)
    (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables} (hT : TablesFor env T)
    (hdne : Provable env dneS) (hS : HaltsSound env) (i : V) :
    let S := G.compressed c W
    let ax := delayAx D
    let A := arithSol S ax T
    Provable env (A i ↔ₒ (msent S ax i).real T (realEnv A (fun _ => falseS))) ∧
    ((msol S ax (ix i)).tr env T ↔ (G.system c).limit W i = true) ∧
    (Provable env (A i) ↔ (G.system c).Provable W fullClock i) := by
  let S := G.compressed c W
  exact ⟨arith_satisfies_eqs env hwf hext hT hdne S (delay_letterless D) i,
    (arith_tr_iff_limit env hwf hext hT hdne hS S (delay_letterless D) i).trans
      (by rw [G.same_limit c W hf hc]),
    (arith_provable_base_iff env hwf hext hT hdne hS S (delay_letterless D) i).trans
      (G.same_base c W hf hc i)⟩

end Graph
end Parallaxis.Repair
