module

public import Parallaxis.TraceLaw
public import Incomplete.Int.CheckerStack

/-!
# The checker order on fork frames

Use Incomplete's actual words and executable decision procedure. The same two
closed probes separate all invalid comparisons, on every mask and already on
a finite fork one level higher than the target word.
-/

@[expose] public section

namespace Parallaxis.Heyting.Fork

open Incomplete.CheckerStack Kind
open HFm

/-- Classical consistency and constructive excluded middle at the first rung. -/
def K : HFm := .neg (.boxC .bot)
def L : HFm := .or (.boxI .bot) (.neg (.boxI .bot))

def formula : List Kind → HFm → HFm
  | [], p => p
  | i :: w, p => formula w (.boxI p)
  | c :: w, p => formula w (.boxC p)

namespace Layout

variable {α : Type} (D : Layout α)

def box : Kind → (World α → Prop) → World α → Prop
  | i => D.I
  | c => D.C

/-- Words follow Incomplete's innermost-first convention. -/
def run : List Kind → (World α → Prop) → World α → Prop
  | [], p => p
  | b :: w, p => run w (D.box b p)

theorem formula_iff (u : List Kind) (p : HFm) (x : World α) :
    Holds D.frame x (formula u p) ↔ D.run u (fun w => Holds D.frame w p) x := by
  induction u generalizing p with
  | nil => exact Iff.rfl
  | cons b u ih =>
    cases b with
    | i => exact ih (.boxI p)
    | c => exact ih (.boxC p)

theorem uniform_box (b : Kind) (p : World α → Prop) : D.Uniform (D.box b p) := by
  cases b
  · exact D.uniformI p
  · exact D.uniformC p

theorem uniform_run (b : Kind) (u : List Kind) (p : World α → Prop) :
    D.Uniform (D.run (b :: u) p) := by
  induction u generalizing b p with
  | nil => exact D.uniform_box b p
  | cons a u ih => exact ih a (D.box b p)

/-- The semantic analogue of conservation for implications between nonempty
stacks. It requires no relation between the two predicate assignments. -/
theorem checker_imp (a b : Kind) (u v : List Kind) (p q : World α → Prop) (x : World α) :
    let r := D.arr (D.run (a :: u) p) (D.run (b :: v) q)
    D.C r x ↔ D.I r x :=
  D.agree_imp (D.uniform_run a u p) (D.uniform_run b v q) x

private theorem box_iff (b : Kind) {p : World α → Prop} (h : D.Uniform p) (x : World α) :
    D.box b p x ↔ D.I p x := by
  cases b
  · exact Iff.rfl
  · exact D.agree h x

private theorem down (b : Kind) (p : World α → Prop) {x y : World α}
    (h : D.frame.acc x y) (a : D.box b p x) : D.box b p y := by
  cases b with
  | i => exact fun _ k => a _ (D.frame.acc_trans h k)
  | c => exact fun _ k => a _ ⟨D.frame.acc_trans h k.1, k.2⟩

private theorem compare (u v : List Kind) (d : u.length ≤ v.length)
    {p q : World α → Prop} (hp : D.Uniform p) (hq : D.Uniform q)
    (mono : ∀ x, p x → q x) (step : ∀ ⦃x y⦄, D.frame.acc x y → q x → q y)
    (x : World α) (h : D.run u p x) : D.run v q x := by
  induction v generalizing u p q with
  | nil =>
    have : u = [] := by simpa using d
    subst u
    exact mono x h
  | cons b v ih =>
    cases u with
    | nil =>
      exact ih [] (by simp) hp (D.uniform_box b q)
        (fun w hw => (D.box_iff b hq w).mpr fun _ e => step e (mono w hw))
        (fun _ _ e => D.down b q e) h
    | cons a u =>
      exact ih u (by simpa using d) (D.uniform_box a p) (D.uniform_box b q)
        (fun w hw => (D.box_iff b hq w).mpr fun y e => mono y ((D.box_iff a hp w).mp hw y e))
        (fun _ _ e => D.down b q e) h

/-- Soundness even for predicates that are not persistent. -/
theorem sound {u v : List Kind} (h : fits u v = true) (p : World α → Prop) (x : World α) :
    D.arr (D.run u p) (D.run v p) x := by
  intro y _ a
  match u, v with
  | [], [] => exact a
  | [], _ :: _ | _ :: _, [] => contradiction
  | l :: u, r :: v =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    refine D.compare u v h.1 (D.uniform_box l p) (D.uniform_box r p) ?_
      (fun _ _ e => D.down r p e) y a
    intro w e
    cases l <;> cases r
    · exact e
    · exact fun z hz => e z hz.1
    · simp at h
    · exact e

private theorem run_cut (full : D.NoGaps) (u : List Kind) {n : ℕ} {p : World α → Prop}
    (cut : ∀ x, p x ↔ D.height x < n) (x : World α) :
    D.run u p x ↔ D.height x < n + u.length := by
  induction u generalizing n p with
  | nil => exact cut x
  | cons b u ih =>
    have hp : D.Uniform p := fun _ _ e hx => (cut _).mpr (e ▸ (cut _).mp hx)
    rw [run, ih (n := n + 1) (fun y => (D.box_iff b hp y).trans (D.shift full cut y))]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem K_cut (full : D.NoGaps) (b : Kind) (u : List Kind) (x : World α) :
    Holds D.frame x (formula (b :: u) K) ↔ D.height x < (b :: u).length := by
  have base : ¬ Holds D.frame none K := by
    intro h
    exact h none (D.frame.le_refl _) (fun _ hu => Nat.not_lt_zero _ hu.1)
  have hit (w : World α) : D.box b (fun t => Holds D.frame t K) w ↔ D.height w < 1 := by
    cases b with
    | i =>
      exact ⟨fun h => Nat.lt_one_iff.mpr (Nat.eq_zero_of_not_pos fun e => base (h none e)),
        fun h _ e => False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq e (Nat.lt_one_iff.mp h)))⟩
    | c =>
      exact ⟨fun h => Nat.lt_one_iff.mpr (Nat.eq_zero_of_not_pos fun e => base (h none ⟨e, D.maximal none⟩)),
        fun h _ e => False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq e.1 (Nat.lt_one_iff.mp h)))⟩
  rw [D.formula_iff, run, D.run_cut full u hit, List.length_cons, Nat.add_comm]

theorem L_cut (full : D.NoGaps) (u : List Kind) (x : World α) :
    Holds D.frame x (formula (i :: u) L) ↔ D.height x < (i :: u).length + 1 := by
  have hit (w : World α) : D.I (fun t => Holds D.frame t L) w ↔ D.height w < 2 :=
    (D.boxed_em (fun _ => False) w).trans (D.ruler full w 2)
  rw [D.formula_iff, run]
  simpa only [box, List.length_cons, Nat.add_comm 2, Nat.add_assoc] using D.run_cut full u hit x

theorem L_classical (u : List Kind) (x : World α) :
    Holds D.frame x (formula (c :: u) L) := by
  have lift (v : List Kind) (p : World α → Prop) (h : ∀ y, p y) : D.run v p x := by
    induction v generalizing p with
    | nil => exact h x
    | cons b v ih =>
      rw [run]
      apply ih
      cases b <;> exact fun _ y _ => h y
  exact (D.formula_iff _ _ _).mpr (lift u _ (fun y => HFm.holds_boxC_lem D.frame y (.boxI .bot)))

/-- Validity of one particular implication on this frame. -/
def Tests (u v : List Kind) (p : HFm) : Prop :=
  ∀ x, Holds D.frame x (.imp (formula u p) (formula v p))

private theorem use_test {u v : List Kind} {p : HFm} (h : D.Tests u v p) (x : World α) :
    Holds D.frame x (formula u p) → Holds D.frame x (formula v p) :=
  h x x (D.frame.le_refl x)

/-- One height above the target depth suffices to witness every rejected comparison. -/
theorem two_tests (full : D.NoGaps) (u v : List Kind)
    (tall : ∃ x, D.height x = v.length + 1) :
    D.Tests u v K ∧ D.Tests u v L ↔ fits u v = true := by
  constructor
  · rintro ⟨k, l⟩
    obtain ⟨top, ht⟩ := tall
    obtain ⟨x, hx⟩ := full top v.length (by omega)
    obtain ⟨m, hm, he⟩ := D.twin x
    have h := D.use_test k m
    match u, v with
    | [], [] => rfl
    | [], b :: v =>
      have pos : 0 < D.height m := by rw [he, hx]; exact Nat.zero_lt_succ _
      have ok : Holds D.frame m K := by
        intro z hz hc
        rw [hm z hz] at hc
        exact hc none ⟨pos, D.maximal none⟩
      have lt := (D.K_cut full b v m).mp (h ok)
      exact (lt.ne (he.trans hx)).elim
    | a :: u, [] =>
      have zero : D.height m = 0 := he.trans hx
      have fail : Holds D.frame m K := h ((D.K_cut full a u m).mpr (by simp [zero]))
      exact (fail m (D.frame.le_refl m) fun _ e =>
        Nat.not_lt_zero _ (lt_of_lt_of_eq e.1 zero)).elim
    | a :: u, b :: v =>
      rw [D.K_cut full a u, D.K_cut full b v] at h
      have d : u.length ≤ v.length := by
        simp only [List.length_cons] at h hx
        omega
      cases a <;> cases b <;> simp [fits, d]
      have lt := (D.L_cut full v top).mp (D.use_test l top (D.L_classical u top))
      exact lt.ne ht
  · intro h
    have all (p : HFm) : D.Tests u v p := by
      intro x y hy hp
      rw [D.formula_iff] at hp ⊢
      exact D.sound h _ x y hy hp
    exact ⟨all K, all L⟩

def Valid (u v : List Kind) := ∀ p, D.Tests u v p

theorem valid_iff (full : D.NoGaps) (u v : List Kind)
    (tall : ∃ x, D.height x = v.length + 1) :
    D.Valid u v ↔ fits u v = true := by
  refine ⟨fun h => (D.two_tests full u v tall).mp ⟨h K, h L⟩, ?_⟩
  intro h p x y hy hp
  rw [D.formula_iff] at hp ⊢
  exact D.sound h _ x y hy hp

end Layout

/-- Exact agreement with both bounded theories on the uniform checker-word
fragment, for every mask. This says nothing about arbitrary modal formulas. -/
theorem arithmetic_order (free : ℕ → Bool) (u v : List Kind) :
    ((masked free).Valid u v ↔ Entails Incomplete.natEnv u v) ∧
    ((masked free).Valid u v ↔ Entails Incomplete.clEnv u v) := by
  rw [Layout.valid_iff _ (masked_full free) u v ⟨some (v.length, true), rfl⟩,
    entails_iff, classical_entails_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem finite_order (u v : List Kind) :
    (finiteFork (v.length + 1)).Valid u v ↔ Entails Incomplete.natEnv u v :=
  ((finiteFork _).valid_iff (finite_full _) u v
    ⟨some (⟨v.length, Nat.lt_succ_self _⟩, true), rfl⟩).trans (entails_iff u v).symm

/-- Each higher crossed law can be chosen independently. The same choices
classify every infinite trace, with the uniform checker order held fixed. -/
theorem realize_profile (profile : ℕ → Bool) :
    ∃ D : Layout ℕ, D.frame.HasRulerLock ∧
      (∀ u v, (D.Valid u v ↔ Entails Incomplete.natEnv u v) ∧
        (D.Valid u v ↔ Entails Incomplete.clEnv u v)) ∧
      (∀ n, (∀ w, Holds D.frame w (crossed (n + 2))) ↔ profile n = true) ∧
      (∀ bits, D.Reads bits ↔ ∀ n, profile n = false → bits (n + 1) = true) := by
  let free : ℕ → Bool
    | 0 => true
    | n + 1 => profile n
  exact ⟨masked free, (masked free).rulerLock, arithmetic_order free,
    masked_crossed free, masked_traces free⟩

end Parallaxis.Heyting.Fork
