import Parallaxis.Interval

/-!
# General Multi-Clock Systems (`MGSys`) and the `2 * |V| * |C|` Flip Separation

In a conjunctive multi-clock system (`MSys`), the Interval Law caps every
individual vertex at `≤ 2` flips and the whole system at `≤ 2 * |V|` active
change levels, independent of the number of clocks `|C|`.

Allowing arbitrary Boolean combinations of multi-clock boxed literals (`MGSys`)
breaks the per-vertex cap `≤ 2` and scales the sharp active-change ceiling to
`2 * |V| * |C|`:
1. **`MGSys.card_activeChanges_le`**: every `MGSys V C` has at most
   `2 * |V| * |C|` active state-change levels on any horizon `N` and any clock
   family `W : C → Clock`.
2. **`mgsys_evenOdd_attains_2kn`**: on `|V| = 1, |C| = 2` with disjoint
   infinite clocks (`even` vs. `odd`), the single-vertex parity-of-living-boxes
   formula `b0t ^^ b0f ^^ b1t ^^ b1f` flips **4 times** (`0 → 1 → 0 → 0 → 1 → 0`),
   attaining the exact ceiling `2 * 1 * 2 = 4` (strictly exceeding both `MSys`'s
   per-vertex ceiling `2` and single-clock `GSys`'s ceiling `|V| + 1 = 2`).
3. **`mgsys_conT_three_flips`**: even with `Con(T)` alone (`fullClock` vs.
   `skipClock {0}`), a single-vertex 2-clock `MGSys` flips **3 times**
   (`0 → 1 → 0 → 1`).
-/

namespace Parallaxis

/-- A general multi-clock self-referential system over vertices `V` and clocks `C`:
each vertex `v` applies an arbitrary Boolean function `f v` to the current
survival table `boxes : V → C → Bool → Bool` of all boxed literals
`□_c (x_w ^^ b)`. -/
structure MGSys (V C : Type*) where
  f : V → (V → C → Bool → Bool) → Bool

namespace MGSys

variable {V C : Type*}

/-- Survival table of all boxed literals `□_c (x_w ^^ b)` at level `n`. -/
def boxesAt (G : MGSys V C) (W : C → Clock) : ℕ → V → C → Bool → Bool
  | 0 => fun _ _ _ => true
  | n + 1 =>
    let prev := boxesAt G W n
    fun w c b => prev w c b && (!W c n || (G.f w prev ^^ b))

/-- Truth value of vertex `v` at level `n`. -/
def val (G : MGSys V C) (W : C → Clock) (n : ℕ) (v : V) : Bool :=
  G.f v (G.boxesAt W n)

/-- Count of active state-change levels below `N`. -/
def activeChanges [Fintype V] (G : MGSys V C) (W : C → Clock) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun m => ∃ v : V, G.val W (m + 1) v ≠ G.val W m v).card

theorem boxesAt_false_of_false (G : MGSys V C) (W : C → Clock) (w : V) (c : C) (b : Bool)
    {m n : ℕ} (hmn : m ≤ n) (hf : G.boxesAt W m w c b = false) :
    G.boxesAt W n w c b = false := by
  induction n, hmn using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    simp only [boxesAt, ih, Bool.false_and]

/-- **Universal `MGSys` Active-Change Cap (`≤ 2 * |V| * |C|`).**
Every boxed atom `(w, c, b)` can transition `true → false` at most once, so
across any clock family `W : C → Clock` and any horizon `N`, at most
`2 * |V| * |C|` levels can exhibit a state change. -/
theorem card_activeChanges_le [Fintype V] [Fintype C] (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N ≤ 2 * Fintype.card V * Fintype.card C := by
  classical
  let died (m : ℕ) (a : V × C × Bool) : Prop :=
    G.boxesAt W m a.1 a.2.1 a.2.2 = true ∧ G.boxesAt W (m + 1) a.1 a.2.1 a.2.2 = false
  let diedSet (a : V × C × Bool) : Finset ℕ := (Finset.range N).filter (fun m => died m a)
  have hcard_one : ∀ a : V × C × Bool, (diedSet a).card ≤ 1 := by
    intro a
    rw [Finset.card_le_one]
    intro m₁ hm₁ m₂ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hf := G.boxesAt_false_of_false W a.1 a.2.1 a.2.2 hlt hm₁.2.2
      have h2 := hm₂.2.1
      rw [hf] at h2
      exact absurd h2 Bool.false_ne_true
    · rfl
    · have hf := G.boxesAt_false_of_false W a.1 a.2.1 a.2.2 hgt hm₂.2.2
      have h1 := hm₁.2.1
      rw [hf] at h1
      exact absurd h1 Bool.false_ne_true
  have hsub :
      ((Finset.range N).filter fun m => ∃ v : V, G.val W (m + 1) v ≠ G.val W m v) ⊆
        Finset.univ.biUnion diedSet := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨v, hv⟩
    have hneq : G.boxesAt W (m + 1) ≠ G.boxesAt W m := fun heq => hv (by simp [val, heq])
    have hex : ∃ a : V × C × Bool, G.boxesAt W (m + 1) a.1 a.2.1 a.2.2 ≠
        G.boxesAt W m a.1 a.2.1 a.2.2 := by
      by_contra hall
      push Not at hall
      apply hneq
      funext w c b
      exact hall (w, c, b)
    rcases hex with ⟨a, ha⟩
    have hd : died m a := by
      unfold died
      cases h1 : G.boxesAt W m a.1 a.2.1 a.2.2
      · have h2 := G.boxesAt_false_of_false W a.1 a.2.1 a.2.2 (Nat.le_succ m) h1
        rw [h1, h2] at ha
        exact absurd rfl ha
      · cases h2 : G.boxesAt W (m + 1) a.1 a.2.1 a.2.2
        · exact ⟨rfl, rfl⟩
        · rw [h1, h2] at ha
          exact absurd rfl ha
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨hm.1, hd⟩⟩
  calc G.activeChanges W N
      ≤ (Finset.univ.biUnion diedSet).card := Finset.card_le_card hsub
    _ ≤ ∑ a : V × C × Bool, (diedSet a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : V × C × Bool, 1 := Finset.sum_le_sum fun a _ => hcard_one a
    _ = Fintype.card (V × C × Bool) := by simp
    _ = 2 * Fintype.card V * Fintype.card C := by
        simp [Fintype.card_prod, Fintype.card_bool]
        ring

end MGSys

/-! ### Sharp 1-vertex 2-clock `MGSys` witnesses -/

/-- Disjoint even/odd clock family on `Bool`. -/
def evenOddClock : Bool → Clock
  | false => fun m => decide (m % 2 = 0)
  | true => fun m => decide (m % 2 = 1)

/-- 1-vertex 2-clock `MGSys`: XOR of all four boxed-literal survival bits. -/
def parityBoxMGSys : MGSys Unit Bool where
  f _ boxes :=
    boxes () false false ^^ boxes () false true ^^ boxes () true false ^^ boxes () true true

/-- **Sharp `2 * |V| * |C|` Attainment (`MGSys` vs `MSys`).**
On `|V| = 1, |C| = 2` with disjoint clocks `evenOddClock`, `parityBoxMGSys`
flips 4 times (`0 → 1 → 0 → 0 → 1 → 0`), attaining the exact ceiling
`2 * 1 * 2 = 4` (strictly doubling both `MSys`'s per-vertex cap `2` and
single-clock `GSys`'s cap `|V| + 1 = 2`). -/
theorem mgsys_evenOdd_attains_2kn :
    parityBoxMGSys.activeChanges evenOddClock 6 = 4 ∧
    (∀ m, m < 6 → parityBoxMGSys.val evenOddClock m () =
      match m with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | _ => false) := by
  exact ⟨by decide, by decide⟩

/-- 1-vertex 2-clock `MGSys` flipping 3 times under `Con(T)` alone (`M = {0}`). -/
def conTMGSys : MGSys Unit Bool where
  f _ boxes := !(boxes () false false ^^ boxes () true true ^^ boxes () true false)

/-- **3 Flips on 1 Vertex under `Con(T)` (`T` vs `T + Con(T)`).** -/
theorem mgsys_conT_three_flips :
    conTMGSys.activeChanges (fun | false => fun _ => true | true => fun m => decide (m ≠ 0)) 4 = 3 := by
  decide

end Parallaxis
