module

public import Parallaxis.Heyting

/-!
# Gödel traces on ruler-locked Heyting frames

One terminal world and a pair per positive height suffice. The pair has identical
modal successors. Only one member can refine to a lower maximal world. The
destination of this refinement controls the Gödel trace.
-/

@[expose] public section

namespace Parallaxis.Heyting

open HFm

/-- On every frame, the Gödel fixed point is constructive consistency. A box
of Gödel sentences cannot have a successor, since that successor would itself
see only Gödel sentences by transitivity. -/
theorem goedel_iff_consistency {W : Type*} (F : HFrame W) (w : W) :
    (toHSys goedelMSys).val F w () ↔ Holds F w (.neg (.boxI .bot)) := by
  rw [goedel_val_iff]
  constructor
  · intro g u hu h
    exact g u hu fun v hv => (h v hv).elim
  · intro h u hu all
    apply h u hu
    intro v hv
    exact (goedel_val_iff F v).mp (all v hv) v (F.le_refl v)
      fun x hx => all x (F.acc_trans hv hx)

/-- The sawtooth construction is ruler-locked but fails the boxed excluded-middle
law already at height two. -/
theorem sawtooth_fails_boxed_em :
    let F := sawtoothFrame 2
    let w := sawtoothR 2 2
    let P := HFm.boxI .bot
    F.HasRulerLock ∧ Holds F w (.boxI (.or P P.neg)) ∧ ¬ Holds F w (.boxI P) := by
  refine ⟨sawtoothFrame_rulerLock _, ?_, ?_⟩
  · intro u hu
    have hm : (sawtoothFrame 2).IsMax u := by
      rintro v (rfl | ⟨hl, _, hv⟩)
      · rfl
      · have low : u.lvl.val < 2 := hu.2
        have high := (v.valid (by rw [hv]; decide)).1
        rw [hl] at low
        omega
    exact HFm.holds_boxC_lem _ _ _ u ⟨hu, hm⟩
  · intro h
    exact h (sawtoothR 2 1) ⟨by decide, by decide⟩ (sawtoothR 2 0) ⟨by decide, by decide⟩

namespace Fork

abbrev World (α : Type) := Option (α × Bool)

/-- `none` is the unique terminal. Positive heights are indexed from zero. -/
def ht {α : Type} (idx : α → ℕ) : World α → ℕ
  | none => 0
  | some (i, _) => idx i + 1

def maxAt {α : Type} (t : Option α) : World α := t.map (·, true)

structure Layout (α : Type) where
  idx : α → ℕ
  target : α → Option α
  lower : ∀ i, ht idx (maxAt (target i)) < idx i + 1

namespace Layout

variable {α : Type} (D : Layout α)

def height := ht D.idx

def up (x y : World α) : Prop :=
  x = y ∨ ∃ i, x = some (i, false) ∧ y = maxAt (D.target i)

private theorem maxAt_eq (t : Option α) {y : World α} (h : D.up (maxAt t) y) :
    y = maxAt t := by
  rcases h with h | ⟨i, hi, _⟩
  · exact h.symm
  · cases t <;> simp [maxAt] at hi

theorem height_le {x y : World α} (h : D.up x y) : D.height y ≤ D.height x := by
  rcases h with rfl | ⟨i, rfl, rfl⟩
  · exact le_rfl
  · exact (D.lower i).le

def frame : HFrame (World α) where
  le := D.up
  acc x y := D.height y < D.height x
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | ⟨i, rfl, rfl⟩) h
    · exact h
    · rw [D.maxAt_eq _ h]
      exact Or.inr ⟨i, rfl, rfl⟩
  le_antisymm := by
    rintro x y (h | ⟨i, rfl, rfl⟩) h'
    · exact h
    · exact D.maxAt_eq _ h'
  acc_trans h k := Nat.lt_trans k h
  acc_wf := InvImage.wf D.height Nat.lt_wfRel.wf
  le_acc h k := Nat.lt_of_lt_of_le k (D.height_le h)
  acc_le h k := Nat.lt_of_le_of_lt (D.height_le k) h

theorem maximal (t : Option α) : D.frame.IsMax (maxAt t) :=
  fun _ => D.maxAt_eq t

/-- Constructive and classical boxes on arbitrary predicates. -/
def I (p : World α → Prop) (w : World α) : Prop := ∀ u, D.frame.acc w u → p u
def C (p : World α → Prop) (w : World α) : Prop := ∀ u, D.frame.accC w u → p u
def arr (p q : World α → Prop) (w : World α) : Prop := ∀ u, D.frame.le w u → p u → q u
def neg (p : World α → Prop) := D.arr p (fun _ => False)
def em (p : World α → Prop) (w : World α) := p w ∨ D.neg p w

def Uniform (p : World α → Prop) : Prop :=
  ∀ ⦃x y⦄, D.height x = D.height y → p x → p y

theorem uniformI (p : World α → Prop) : D.Uniform (D.I p) :=
  fun _ _ e h u hu => h u (lt_of_lt_of_eq hu e.symm)

theorem uniformC (p : World α → Prop) : D.Uniform (D.C p) :=
  fun _ _ e h u hu => h u ⟨lt_of_lt_of_eq hu.1 e.symm, hu.2⟩

theorem twin (u : World α) :
    ∃ v, D.frame.IsMax v ∧ D.height v = D.height u := by
  cases u with
  | none => exact ⟨_, D.maximal none, rfl⟩
  | some x => exact ⟨_, D.maximal (some x.1), rfl⟩

theorem agree {p : World α → Prop} (h : D.Uniform p) (w : World α) :
    D.C p w ↔ D.I p w := by
  refine ⟨fun a u hu => ?_, fun a u hu => a u hu.1⟩
  obtain ⟨v, m, e⟩ := D.twin u
  exact h e (a v ⟨lt_of_eq_of_lt e hu, m⟩)

/-- Transfer holds on every implication between height-invariant predicates.
An extension of an accessible world is still accessible. -/
theorem agree_imp {p q : World α → Prop} (hp : D.Uniform p) (hq : D.Uniform q)
    (w : World α) : D.C (D.arr p q) w ↔ D.I (D.arr p q) w := by
  refine ⟨fun a u hu x hx px => ?_, fun a u hu => a u hu.1⟩
  obtain ⟨v, m, e⟩ := D.twin x
  exact hq e (a v ⟨lt_of_eq_of_lt e (D.frame.acc_le hu hx), m⟩ v
    (D.frame.le_refl v) (hp e.symm px))

theorem double_transfer (p : World α → Prop) (w : World α) :
    D.C (D.arr (D.C p) (D.I p)) w ↔ D.I (D.arr (D.C p) (D.I p)) w :=
  D.agree_imp (D.uniformC p) (D.uniformI p) w

theorem markov (p : World α → Prop) (w : World α) :
    D.I (D.neg (D.neg (D.I p))) w → D.I (D.I p) w := by
  intro h u hu
  obtain ⟨v, m, e⟩ := D.twin u
  by_contra hn
  apply h v (lt_of_eq_of_lt e hu) v (D.frame.le_refl v)
  intro x hx
  rw [m x hx]
  exact fun hv => hn (D.uniformI p e hv)

theorem boxed_em (p : World α → Prop) (w : World α) :
    D.I (D.em (D.I p)) w ↔ D.I (D.I p) w := by
  refine ⟨fun h u hu => ?_, fun h u hu => Or.inl (h u hu)⟩
  induction u using D.frame.acc_wf.induction with
  | h u ih =>
    cases u with
    | none => exact fun v hv => False.elim (Nat.not_lt_zero _ hv)
    | some x =>
      rcases h (some (x.1, false)) hu with hit | miss
      · exact hit
      · have step : D.frame.acc (some x) (maxAt (D.target x.1)) := D.lower _
        exact False.elim (miss _ (Or.inr ⟨x.1, rfl, rfl⟩) (ih _ step (D.frame.acc_trans hu step)))

theorem rulerLock : D.frame.HasRulerLock := by
  intro w n
  induction n generalizing w with
  | zero => exact Iff.rfl
  | succ n ih =>
    have hu : D.Uniform (fun x => Holds D.frame x (iterBoxI n)) := by
      cases n with
      | zero => exact fun _ _ _ h => h
      | succ k => exact D.uniformI (fun x => Holds D.frame x (iterBoxI k))
    refine Iff.trans ?_ (D.agree hu w)
    exact ⟨fun h x hx => (ih x).mp (h x hx), fun h x hx => (ih x).mpr (h x hx)⟩

/-- Every lower height occurs. -/
def NoGaps := ∀ (w : World α) (n : ℕ), n < D.height w → ∃ u, D.height u = n

theorem shift (full : D.NoGaps) {p : World α → Prop} {n : ℕ}
    (hp : ∀ w, p w ↔ D.height w < n) (w : World α) :
    D.I p w ↔ D.height w < n + 1 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨u, e⟩ := full w n hn
    exact (Nat.lt_irrefl n) (e ▸ (hp u).mp (h u (lt_of_eq_of_lt e hn)))
  · intro h u hu
    exact (hp u).mpr (lt_of_lt_of_le hu (Nat.le_of_lt_succ h))

theorem ruler (full : D.NoGaps) (w : World α) (n : ℕ) :
    Holds D.frame w (iterBoxI n) ↔ D.height w < n := by
  induction n generalizing w with
  | zero => exact ⟨False.elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih => exact D.shift full ih w

theorem rank [Fintype (World α)] (full : D.NoGaps) (w : World α) :
    D.frame.rankI w = D.height w := by
  have h (n) := (D.frame.holds_iterBoxI_iff w n).symm.trans (D.ruler full w n)
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((h _).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((h _).mp (Nat.lt_succ_self _)))

theorem bottom (w : World α) : Holds D.frame w (.boxI .bot) ↔ D.height w = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_not_pos (fun hp => h none hp)
  · intro e u hu
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq hu e)

/-- At a positive height the maximal member always satisfies Gödel. Its twin
fails exactly when its refinement goes all the way to the terminal. -/
theorem goedel (i : α) (b : Bool) :
    (toHSys goedelMSys).val D.frame (some (i, b)) () ↔ b = true ∨ D.target i ≠ none := by
  rw [goedel_iff_consistency]
  constructor
  · intro h
    cases b with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr fun e => h _ (Or.inr ⟨i, rfl, rfl⟩) ((D.bottom _).mpr ?_)
      rw [e]; rfl
  · rintro h u (rfl | ⟨j, e, rfl⟩) hu
    · exact Nat.succ_ne_zero _ ((D.bottom _).mp hu)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      have ne := h.resolve_left (by decide)
      have hz := (D.bottom _).mp hu
      cases ht : D.target i with
      | none => exact ne ht
      | some k => rw [ht] at hz; exact Nat.succ_ne_zero _ hz

/-- One observation at each positive height, in increasing accessibility order. -/
def Reads (bits : α → Bool) : Prop :=
  ∃ r : α → World α, (∀ i, D.height (r i) = D.idx i + 1) ∧
    (∀ i j, D.idx i < D.idx j → D.frame.acc (r j) (r i)) ∧
    ∀ i, (toHSys goedelMSys).val D.frame (r i) () ↔ bits i = true

theorem reads_iff (inj : Function.Injective D.idx) (bits : α → Bool) :
    D.Reads bits ↔ ∀ i, D.target i ≠ none → bits i = true := by
  constructor
  · rintro ⟨r, h, _, v⟩ i hi
    apply (v i).mp
    have e := h i
    cases hr : r i with
    | none => rw [hr] at e; exact (Nat.succ_ne_zero _ e.symm).elim
    | some x =>
      rw [hr] at e
      obtain ⟨j, b⟩ := x
      have : j = i := inj (Nat.succ.inj e)
      subst j
      exact (D.goedel i b).mpr (Or.inr hi)
  · intro h
    exact ⟨fun i => some (i, bits i), fun _ => rfl, fun _ _ e => Nat.succ_lt_succ e,
      fun i => (D.goedel i _).trans ⟨fun b => b.elim id (h i), Or.inl⟩⟩

end Layout

/-- At height one the only lower height is zero. At each later height the
mask permits both bits (true) or forces a one (false). -/
def masked (free : ℕ → Bool) : Layout ℕ where
  idx := id
  target
    | 0 => none
    | n + 1 => if free (n + 1) then none else some n
  lower := by
    rintro (_ | n)
    · exact Nat.zero_lt_succ _
    · simp only [id]; split
      · exact Nat.zero_lt_succ _
      · exact Nat.lt_succ_self _

theorem masked_full (free : ℕ → Bool) : (masked free).NoGaps := by
  rintro _ (_ | n) _
  · exact ⟨none, rfl⟩
  · exact ⟨some (n, true), rfl⟩

theorem masked_traces (free bits : ℕ → Bool) :
    (masked free).Reads bits ↔ ∀ n, free (n + 1) = false → bits (n + 1) = true := by
  rw [Layout.reads_iff _ (Function.injective_id)]
  constructor
  · intro h n hn
    exact h (n + 1) (by simp [masked, hn])
  · intro force
    rintro (_ | n) h
    · exact (h rfl).elim
    · exact force n (by simpa [masked] using h)

/-- A single countable frame and a single fixed point realize every sequence.
Only the chosen chain varies. -/
theorem arbitrary_trace (bits : ℕ → Bool) : (masked fun _ => true).Reads bits :=
  (masked_traces _ _).mpr (by simp)

theorem stabilized_trace (bits : ℕ → Bool) :
    (masked fun _ => false).Reads bits ↔ ∀ n, bits (n + 1) = true := by
  simp [masked_traces]

def finiteFork (N : ℕ) : Layout (Fin N) where
  idx := Fin.val
  target _ := none
  lower _ := Nat.zero_lt_succ _

theorem finite_full (N : ℕ) : (finiteFork N).NoGaps := by
  rintro w (_ | n) h
  · exact ⟨none, rfl⟩
  · cases w with
    | none => exact (Nat.not_lt_zero _ h).elim
    | some x =>
      have hn : n < x.1.val := Nat.lt_of_succ_lt_succ h
      exact ⟨some (⟨n, hn.trans x.1.isLt⟩, true), rfl⟩

theorem finite_trace {N : ℕ} (bits : Fin N → Bool) : (finiteFork N).Reads bits :=
  ((finiteFork N).reads_iff Fin.val_injective bits).mpr fun _ h => (h rfl).elim

theorem finite_size (N : ℕ) : Fintype.card (World (Fin N)) = 2 * N + 1 := by
  simp [World, Fintype.card_option, Nat.mul_comm]

end Fork
end Parallaxis.Heyting
