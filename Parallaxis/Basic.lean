module

public import Mathlib
public import Descent.Core.Defect

/-!
# Multi-clock self-referential systems under GL provability semantics

A clock `W : ℕ → Bool` marks the visible levels of a theory extension `T + A`
over `ω`. In a multi-clock system `MSys V E C`, each edge `e : E` carries a
clock index `clk e : C`, and vertex `v` asserts

`x_v(n) = ν v ^^ ⋀_{src e = v} (a e ^^ □_{clk e}(x_{tgt e} ^^ b e, n))`

where `□_c φ` at level `n` means `φ` holds at every level `m < n` with
`W c m = true`.

To make evaluation structurally recursive and kernel-reducible (`decide`),
`boxesAt` tracks the surviving boxed literals inductively on `n : ℕ`.
-/

@[expose] public section

namespace Parallaxis

/-- A clock is a decidable visibility predicate on `ℕ` (the levels `m` where a
theory extension's axioms hold). -/
abbrev Clock := ℕ → Bool

/-- A finite multi-clock self-referential system of boxed-literal conjunctions,
generalizing `Holes.Sys` by tagging each edge with a clock `clk : E → C`. -/
structure MSys (V E C : Type*) where
  src : E → V
  tgt : E → V
  clk : E → C
  a : E → Bool
  b : E → Bool
  ν : V → Bool

namespace MSys

variable {V E C : Type*} [Fintype E] [DecidableEq V]

/-- Evaluate vertex `v` given the current survival state `boxes : E → Bool` of all edges. -/
def evalAt (S : MSys V E C) (boxes : E → Bool) (v : V) : Bool :=
  S.ν v ^^ decide (∀ e : E, S.src e = v → (S.a e ^^ boxes e) = true)

/-- Survival state of every edge's boxed literal at level `n` under clock family `W`,
computed by structural recursion on `n`. -/
def boxesAt (S : MSys V E C) (W : C → Clock) : ℕ → E → Bool
  | 0 => fun _ => true
  | n + 1 =>
    let prev := boxesAt S W n
    fun e => prev e && (!W (S.clk e) n || (evalAt S prev (S.tgt e) ^^ S.b e))

/-- Truth value of sentence `v` at level `n` under clock family `W : C → Clock`. -/
def val (S : MSys V E C) (W : C → Clock) (n : ℕ) (v : V) : Bool :=
  evalAt S (boxesAt S W n) v

/-- The literal under the box of edge `e` holds at level `m`. -/
def lit (S : MSys V E C) (W : C → Clock) (e : E) (m : ℕ) : Prop :=
  (S.val W m (S.tgt e) ^^ S.b e) = true

/-- The boxed literal of edge `e` holds at level `n` on its clock `W (S.clk e)`. -/
def boxAt (S : MSys V E C) (W : C → Clock) (e : E) (n : ℕ) : Prop :=
  ∀ m, m < n → W (S.clk e) m = true → S.lit W e m

theorem boxesAt_eq_true_iff (S : MSys V E C) (W : C → Clock) (e : E) (n : ℕ) :
    S.boxesAt W n e = true ↔ S.boxAt W e n := by
  induction n with
  | zero =>
    simp [boxesAt, boxAt]
  | succ n ih =>
    simp only [boxesAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    rw [ih]
    unfold boxAt lit val
    constructor
    · rintro ⟨hprev, hnow⟩ m hm hwm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact hprev m hlt hwm
      · rcases hnow with hwf | hlit
        · rw [hwm] at hwf; exact Bool.noConfusion hwf
        · exact hlit
    · intro h
      refine ⟨fun m hm => h m (Nat.lt_succ_of_lt hm), ?_⟩
      cases hwn : W (S.clk e) n
      · left; rfl
      · right; exact h n (Nat.lt_succ_self n) hwn

instance (S : MSys V E C) (W : C → Clock) (e : E) (m : ℕ) : Decidable (S.lit W e m) := by
  unfold lit; infer_instance

instance (S : MSys V E C) (W : C → Clock) (e : E) (n : ℕ) : Decidable (S.boxAt W e n) :=
  decidable_of_iff (S.boxesAt W n e = true) (S.boxesAt_eq_true_iff W e n)

/-- The cumulative tick count of clock `W` strictly below level `n`. -/
def ticks (W : Clock) (n : ℕ) : ℕ :=
  (Finset.range n).filter (fun m => W m = true) |>.card

end MSys

end Parallaxis
