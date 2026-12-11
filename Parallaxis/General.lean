module

public import Parallaxis.Interval

/-!
# General Multi-Clock Systems (`MGSys`) and the Exact `|C| * (|V| + 1)` Ceiling

In a conjunctive multi-clock system (`MSys`), the Interval Law caps every
individual vertex at `≤ 2` flips and the whole system at `≤ 2 * |V|` active
change levels, independent of the number of clocks `|C|`.

Allowing arbitrary Boolean combinations of multi-clock boxed literals (`MGSys`)
breaks the per-vertex cap `≤ 2` and scales the sharp active-change ceiling to
`MGSys.sharpBound |V| |C| := if |V| = 0 then 0 else |C| * (|V| + 1)`:

1. **Exact Upper Bound (`MGSys.card_activeChanges_le_sharp`,
   `MGSys.card_activeChanges_le_clock_mul_succ`)**: on any clock `c`, before its
   first tick all `2 * |V|` boxed literals survive; its very first tick kills
   one polarity for *every* vertex simultaneously (`|V|` boxes at once), leaving
   at most `|V|` surviving boxes that can die at most at `|V|` further levels.
   Thus each clock contributes at most `|V| + 1` death levels, giving the
   universal bound `|C| * (|V| + 1)` (and `0` when `V` or `C` is empty). This
   strictly strengthens the naive per-box count `2 * |V| * |C|`
   (`MGSys.card_activeChanges_le`) whenever `|V| ≥ 2` and `|C| ≥ 1`, and
   specializes to `|V| + 1` at `|C| = 1`.
2. **General Parameterwise Sharpness (`mgsys_attains_sharp_bound`)**: for
   *every* `(n, k) : ℕ × ℕ`, the explicit system `sharpMGSys n k` on the
   infinite clock family `sharpClock n k` attains `activeChanges = sharpBound n k`
   for every horizon `N ≥ sharpBound n k`.
3. **Concrete Kernel-Checked Witnesses**:
   - `mgsys_twoVert_twoClock_attains_six`: `(n, k) = (2, 2)` attains `6 = 2 * (2 + 1)`
     active changes (strictly below `2 * 2 * 2 = 8`).
   - `mgsys_threeVert_twoClock_attains_eight`: `(n, k) = (3, 2)` attains
     `8 = 2 * (3 + 1)` active changes.
   - `mgsys_evenOdd_attains_2kn`: `(n, k) = (1, 2)` on disjoint even/odd clocks
     attains `4 = 2 * (1 + 1) = 2 * 1 * 2` (doubling `MSys`'s per-vertex cap `2`).
   - `mgsys_conT_three_flips`: `(n, k) = (1, 2)` flips `3` times under `Con(T)`
     alone (`T` vs. `T + Con(T)`).
-/

@[expose] public section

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

/-- Exact sharp active-change ceiling as a function of vertex count `n` and
clock count `k`: `0` when `n = 0`, and `k * (n + 1)` when `n > 0`. -/
def sharpBound (n k : ℕ) : ℕ :=
  if n = 0 then 0 else k * (n + 1)

theorem boxesAt_false_of_false (G : MGSys V C) (W : C → Clock) (w : V) (c : C) (b : Bool)
    {m n : ℕ} (hmn : m ≤ n) (hf : G.boxesAt W m w c b = false) :
    G.boxesAt W n w c b = false := by
  induction n, hmn using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    simp only [boxesAt, ih, Bool.false_and]

theorem card_activeChanges_eq_zero_of_isEmpty_vert [Fintype V] [IsEmpty V]
    (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N = 0 := by
  unfold activeChanges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ ⟨v, _⟩
  exact IsEmpty.false v

/-- **First-Tick Upper Bound (`≤ |C| * (|V| + 1)`).**
For each clock `c`, before its first tick `m₀` no `c`-box can die; at `m₀`
every vertex `w` kills polarity `G.val W m₀ w` simultaneously, leaving at most
one surviving polarity `!(G.val W m₀ w)` per vertex for all levels `> m₀`.
Hence clock `c` contributes at most `1 + |V|` death levels, and all clocks
combined contribute at most `|C| * (|V| + 1)` active state changes. -/
theorem card_activeChanges_le_clock_mul_succ [Fintype V] [Fintype C]
    (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N ≤ Fintype.card C * (Fintype.card V + 1) := by
  classical
  let clockDied (c : C) (m : ℕ) : Prop :=
    ∃ (w : V) (b : Bool),
      G.boxesAt W m w c b = true ∧ G.boxesAt W (m + 1) w c b = false
  let clockSet (c : C) : Finset ℕ := (Finset.range N).filter (fun m => clockDied c m)
  have hclock_le : ∀ c : C, (clockSet c).card ≤ Fintype.card V + 1 := by
    intro c
    by_cases htick : ∃ m, W c m = true
    · let m₀ := Nat.find htick
      have hm₀_tick : W c m₀ = true := Nat.find_spec htick
      have hbefore : ∀ m < m₀, W c m = false := fun m hm =>
        Bool.eq_false_iff.mpr (Nat.find_min htick hm)
      have hkilled : ∀ w : V, G.boxesAt W (m₀ + 1) w c (G.val W m₀ w) = false := by
        intro w
        simp [boxesAt, val, hm₀_tick]
      let remDied (w : V) (m : ℕ) : Prop :=
        G.boxesAt W m w c (!G.val W m₀ w) = true ∧
        G.boxesAt W (m + 1) w c (!G.val W m₀ w) = false
      let remSet (w : V) : Finset ℕ := (Finset.range N).filter (fun m => remDied w m)
      have hrem_one : ∀ w : V, (remSet w).card ≤ 1 := by
        intro w
        rw [Finset.card_le_one]
        intro m₁ hm₁ m₂ hm₂
        rw [Finset.mem_filter] at hm₁ hm₂
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have hf := G.boxesAt_false_of_false W w c (!G.val W m₀ w) hlt hm₁.2.2
          have h2 := hm₂.2.1
          rw [hf] at h2
          exact absurd h2 Bool.false_ne_true
        · rfl
        · have hf := G.boxesAt_false_of_false W w c (!G.val W m₀ w) hgt hm₂.2.2
          have h1 := hm₁.2.1
          rw [hf] at h1
          exact absurd h1 Bool.false_ne_true
      have herase_sub : (clockSet c).erase m₀ ⊆ Finset.univ.biUnion remSet := by
        intro m hm
        rw [Finset.mem_erase, Finset.mem_filter] at hm
        rcases hm with ⟨hne, hmr, w, b, htrue, hfalse⟩
        have htick_m : W c m = true := by
          by_contra hnt
          have hwf : W c m = false := Bool.eq_false_iff.mpr hnt
          have hsame : G.boxesAt W (m + 1) w c b = G.boxesAt W m w c b := by
            simp [boxesAt, hwf]
          rw [htrue] at hsame
          rw [hsame] at hfalse
          exact Bool.false_ne_true hfalse.symm
        have hge : m₀ ≤ m := Nat.find_min' htick htick_m
        have hgt : m₀ + 1 ≤ m := by omega
        have hdead_same : G.boxesAt W m w c (G.val W m₀ w) = false :=
          G.boxesAt_false_of_false W w c (G.val W m₀ w) hgt (hkilled w)
        have hb_eq : b = !G.val W m₀ w := by
          cases hb : b <;> cases hv : G.val W m₀ w
          · rw [hb] at htrue; rw [hv] at hdead_same; rw [hdead_same] at htrue
            exact absurd htrue Bool.false_ne_true
          · rfl
          · rfl
          · rw [hb] at htrue; rw [hv] at hdead_same; rw [hdead_same] at htrue
            exact absurd htrue Bool.false_ne_true
        subst hb_eq
        exact Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨hmr, htrue, hfalse⟩⟩
      have herase_le : ((clockSet c).erase m₀).card ≤ Fintype.card V :=
        calc ((clockSet c).erase m₀).card
            ≤ (Finset.univ.biUnion remSet).card := Finset.card_le_card herase_sub
          _ ≤ ∑ w : V, (remSet w).card := Finset.card_biUnion_le
          _ ≤ ∑ _w : V, 1 := Finset.sum_le_sum fun w _ => hrem_one w
          _ = Fintype.card V := by simp
      have hcard_erase : (clockSet c).card ≤ ((clockSet c).erase m₀).card + 1 := by
        by_cases hmem : m₀ ∈ clockSet c
        · rw [Finset.card_erase_of_mem hmem]
          have hpos : 0 < (clockSet c).card := Finset.card_pos.mpr ⟨m₀, hmem⟩
          omega
        · rw [Finset.erase_eq_of_notMem hmem]
          omega
      exact le_trans hcard_erase (Nat.add_le_add_right herase_le 1)
    · have hempty : clockSet c = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ ⟨w, b, htrue, hfalse⟩
        have hwf : W c m = false := Bool.eq_false_iff.mpr fun h => htick ⟨m, h⟩
        have hsame : G.boxesAt W (m + 1) w c b = G.boxesAt W m w c b := by
          simp [boxesAt, hwf]
        rw [htrue] at hsame
        rw [hsame] at hfalse
        exact Bool.false_ne_true hfalse.symm
      simp [hempty]
  have hsub :
      ((Finset.range N).filter fun m => ∃ v : V, G.val W (m + 1) v ≠ G.val W m v) ⊆
        Finset.univ.biUnion clockSet := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨v, hv⟩
    have hneq : G.boxesAt W (m + 1) ≠ G.boxesAt W m := fun heq => hv (by simp [val, heq])
    have hex : ∃ w c b, G.boxesAt W (m + 1) w c b ≠ G.boxesAt W m w c b := by
      by_contra hall
      push Not at hall
      apply hneq
      funext w c b
      exact hall w c b
    rcases hex with ⟨w, c, b, ha⟩
    have hd : clockDied c m := by
      refine ⟨w, b, ?_⟩
      cases h1 : G.boxesAt W m w c b
      · have h2 := G.boxesAt_false_of_false W w c b (Nat.le_succ m) h1
        rw [h1, h2] at ha
        exact absurd rfl ha
      · cases h2 : G.boxesAt W (m + 1) w c b
        · exact ⟨rfl, rfl⟩
        · rw [h1, h2] at ha
          exact absurd rfl ha
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hm.1, hd⟩⟩
  calc G.activeChanges W N
      ≤ (Finset.univ.biUnion clockSet).card := Finset.card_le_card hsub
    _ ≤ ∑ c : C, (clockSet c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : C, (Fintype.card V + 1) := Finset.sum_le_sum fun c _ => hclock_le c
    _ = Fintype.card C * (Fintype.card V + 1) := by simp

theorem card_activeChanges_eq_zero_of_isEmpty_clock [Fintype V] [Fintype C] [IsEmpty C]
    (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N = 0 := by
  have h := G.card_activeChanges_le_clock_mul_succ W N
  simp at h
  exact h

/-- **Exact Universal `MGSys` Active-Change Ceiling (`sharpBound |V| |C|`).**
Combines the empty-vertex case (`0`) with the first-tick bound `|C| * (|V| + 1)`
for all finite `V, C`. -/
theorem card_activeChanges_le_sharp [Fintype V] [Fintype C]
    (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N ≤ sharpBound (Fintype.card V) (Fintype.card C) := by
  unfold sharpBound
  split_ifs with hV
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [G.card_activeChanges_eq_zero_of_isEmpty_vert W N]
  · exact G.card_activeChanges_le_clock_mul_succ W N

/-- **Coarse Per-Box Active-Change Bound (`≤ 2 * |V| * |C|`).**
Immediate corollary of `card_activeChanges_le_sharp`; agrees with the sharp
ceiling when `|V| = 0`, `|C| = 0`, or `|V| = 1`, and is strictly looser for
`|V| ≥ 2` and `|C| ≥ 1`. -/
theorem card_activeChanges_le [Fintype V] [Fintype C] (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    G.activeChanges W N ≤ 2 * Fintype.card V * Fintype.card C := by
  have h := G.card_activeChanges_le_sharp W N
  unfold sharpBound at h
  split_ifs at h with hV
  · omega
  · have h1 : Fintype.card V + 1 ≤ 2 * Fintype.card V := by omega
    calc G.activeChanges W N
        ≤ Fintype.card C * (Fintype.card V + 1) := h
      _ ≤ Fintype.card C * (2 * Fintype.card V) := Nat.mul_le_mul_left _ h1
      _ = 2 * Fintype.card V * Fintype.card C := by ring

end MGSys

/-! ### General `(n, k)` Sharpness Construction (`sharpBound n k`) -/

/-- Smallest index `i : Fin n` with `p i = true`, if any. -/
def firstFin : ∀ (n : ℕ), (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p 0 then some 0
    else (firstFin n (fun i => p i.succ)).map Fin.succ

/-- Decidable existential over `Fin n`. -/
def anyFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  (firstFin n p).isSome

private theorem firstFin_eq_none :
    ∀ {n : ℕ} {p : Fin n → Bool}, (∀ i, p i = false) → firstFin n p = none
  | 0, _, _ => rfl
  | n + 1, p, h => by
    simp only [firstFin, h 0, Bool.false_eq_true, ↓reduceIte]
    rw [firstFin_eq_none fun i => h i.succ]
    rfl

private theorem firstFin_eq_some :
    ∀ {n : ℕ} {p : Fin n → Bool} {i : Fin n},
      (∀ j : Fin n, j.1 < i.1 → p j = false) → p i = true → firstFin n p = some i
  | 0, _, i, _, _ => i.elim0
  | n + 1, p, ⟨0, _⟩, _, hi => by
    change p 0 = true at hi
    simp [firstFin, hi]
  | n + 1, p, ⟨i + 1, hlt⟩, hlo, hi => by
    have h0 : p 0 = false := hlo 0 (Nat.zero_lt_succ i)
    simp only [firstFin, h0, Bool.false_eq_true, ↓reduceIte]
    have ih := firstFin_eq_some (n := n) (p := fun j => p j.succ)
      (i := ⟨i, Nat.lt_of_succ_lt_succ hlt⟩)
      (fun j hj => hlo j.succ (Nat.succ_lt_succ hj)) hi
    rw [ih]
    rfl

private theorem anyFin_eq_false {n : ℕ} {p : Fin n → Bool} (h : ∀ i, p i = false) :
    anyFin n p = false := by
  simp [anyFin, firstFin_eq_none h]

private theorem anyFin_eq_true_of_mem :
    ∀ {n : ℕ} {p : Fin n → Bool} (i : Fin n), p i = true → anyFin n p = true
  | 0, _, i, _ => i.elim0
  | n + 1, p, ⟨0, _⟩, hi => by
    change p 0 = true at hi
    simp [anyFin, firstFin, hi]
  | n + 1, p, ⟨i + 1, hlt⟩, hi => by
    unfold anyFin firstFin
    cases h0 : p 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      exact anyFin_eq_true_of_mem (n := n) (p := fun j => p j.succ)
        ⟨i, Nat.lt_of_succ_lt_succ hlt⟩ hi
    · simp

/-- Infinite clock family partitioning `0 .. k * (n + 1) - 1` into `k`
sequential blocks of length `n + 1`, then ticking all clocks from
`k * (n + 1)` onward. -/
def sharpClock (n k : ℕ) : Fin k → Clock :=
  fun c m => decide (m / (n + 1) = c.1 ∨ k * (n + 1) ≤ m)

theorem isInfinite_sharpClock (n k : ℕ) (c : Fin k) :
    MSys.IsInfinite (sharpClock n k c) := by
  intro N
  refine ⟨max N (k * (n + 1)), le_max_left _ _, ?_⟩
  simp [sharpClock]

/-- Explicit `MGSys (Fin n) (Fin k)` attaining `MGSys.sharpBound n k` on
`sharpClock n k`. -/
def sharpMGSys (n k : ℕ) : MGSys (Fin n) (Fin k) where
  f v boxes :=
    match firstFin k (fun c => anyFin n (fun i => boxes i c true)) with
    | none => false
    | some c =>
      if boxes ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.2⟩ c false then
        false
      else
        match firstFin n (fun i => boxes i c true) with
        | none => false
        | some i => decide (v = i)

/-- Expected survival table of `(sharpMGSys n k, sharpClock n k)` at level
`m ≤ k * (n + 1)`. -/
private def sharpBoxesSpec (n k m : ℕ) (i : Fin n) (c : Fin k) (b : Bool) : Bool :=
  if c.1 < m / (n + 1) then false
  else if c.1 = m / (n + 1) then
    if m % (n + 1) = 0 then true
    else if b = false then false
    else decide (m % (n + 1) - 1 ≤ i.1)
  else true

private theorem sharpMGSys_f_spec {n k m : ℕ} (hm : m < k * (n + 1)) (v : Fin n) :
    (sharpMGSys n k).f v (sharpBoxesSpec n k m) =
      if m % (n + 1) = 0 then false else decide (v.1 = m % (n + 1) - 1) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.2
  have hc₀ : m / (n + 1) < k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hm
  let c₀ : Fin k := ⟨m / (n + 1), hc₀⟩
  have hfirst_c :
      firstFin k (fun c => anyFin n (fun i => sharpBoxesSpec n k m i c true)) = some c₀ := by
    apply firstFin_eq_some
    · intro c hc
      apply anyFin_eq_false
      intro i
      simp [sharpBoxesSpec, c₀] at hc ⊢
      simp [hc]
    · apply anyFin_eq_true_of_mem ⟨n - 1, by omega⟩
      have hmod : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
      simp only [sharpBoxesSpec, c₀, lt_self_iff_false, ↓reduceIte, Bool.true_eq_false]
      split_ifs with h0
      · rfl
      · simp; omega
  simp only [sharpMGSys, hfirst_c]
  by_cases hmod0 : m % (n + 1) = 0
  · have hzero : sharpBoxesSpec n k m ⟨0, hn⟩ c₀ false = true := by
      simp [sharpBoxesSpec, c₀, hmod0]
    simp [hzero, hmod0]
  · have hzero : sharpBoxesSpec n k m ⟨0, hn⟩ c₀ false = false := by
      simp [sharpBoxesSpec, c₀, hmod0]
    have hmod_lt : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
    let i₀ : Fin n := ⟨m % (n + 1) - 1, by omega⟩
    have hfirst_i :
        firstFin n (fun i => sharpBoxesSpec n k m i c₀ true) = some i₀ := by
      apply firstFin_eq_some
      · intro j hj
        simp only [sharpBoxesSpec, c₀, lt_self_iff_false, ↓reduceIte, hmod0, Bool.true_eq_false,
          decide_eq_false_iff_not]
        have : j.1 < m % (n + 1) - 1 := hj
        omega
      · simp [sharpBoxesSpec, c₀, hmod0, i₀]
    simp only [hzero, Bool.false_eq_true, ↓reduceIte, hfirst_i, hmod0]
    simp [i₀, Fin.ext_iff]

private theorem sharpMGSys_boxesAt (n k : ℕ) :
    ∀ m, m ≤ k * (n + 1) →
      (sharpMGSys n k).boxesAt (sharpClock n k) m = sharpBoxesSpec n k m := by
  intro m
  induction m with
  | zero =>
    intro _
    funext i c b
    simp [MGSys.boxesAt, sharpBoxesSpec]
  | succ m ih =>
    intro hle
    have hlt : m < k * (n + 1) := Nat.lt_of_succ_le hle
    have ihm := ih (Nat.le_of_lt hlt)
    funext i c b
    simp only [MGSys.boxesAt, ihm, sharpMGSys_f_spec hlt i]
    have hmod_lt : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
    have hnotge : ¬ k * (n + 1) ≤ m := by omega
    by_cases hwrap : m % (n + 1) = n
    · have hdiv_succ : (m + 1) / (n + 1) = m / (n + 1) + 1 := by
        have h1 : m + 1 = (m / (n + 1) + 1) * (n + 1) := by
          have := Nat.div_add_mod m (n + 1)
          nlinarith
        rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos n)]
      have hmod_succ : (m + 1) % (n + 1) = 0 := by
        have h1 : m + 1 = (m / (n + 1) + 1) * (n + 1) := by
          have := Nat.div_add_mod m (n + 1)
          nlinarith
        rw [h1, Nat.mul_mod_left]
      by_cases hclt : c.1 < m / (n + 1)
      · have h1 : c.1 < m / (n + 1) + 1 := by omega
        simp [sharpBoxesSpec, hclt, hdiv_succ, h1]
      · by_cases hceq : c.1 = m / (n + 1)
        · have h1 : c.1 < m / (n + 1) + 1 := by omega
          have hclk : sharpClock n k c m = true := by simp [sharpClock, hceq]
          have hn0 : n ≠ 0 := by have := i.2; omega
          simp only [sharpBoxesSpec, hceq, lt_self_iff_false, ↓reduceIte, hwrap, hn0, hclk,
            Bool.not_true, Bool.false_or, hdiv_succ]
          cases b
          · simp
          · simp only [Bool.true_eq_false, ↓reduceIte, Bool.bne_true]
            have hi := i.2
            by_cases heq : i.1 = n - 1
            · simp [heq]
            · have hlt_i : ¬ (n - 1 ≤ i.1) := by omega
              simp [hlt_i]
        · have hclk : sharpClock n k c m = false := by
            simp [sharpClock, hnotge, Ne.symm hceq]
          have h1 : ¬ c.1 < m / (n + 1) + 1 := by omega
          by_cases hceq1 : c.1 = m / (n + 1) + 1
          · simp [sharpBoxesSpec, hclk, hdiv_succ, hmod_succ, hceq1]
          · simp [sharpBoxesSpec, hclt, hceq, hclk, hdiv_succ, h1, hceq1]
    · have hmod_succ_lt : m % (n + 1) + 1 < n + 1 := by omega
      have hdiv_succ : (m + 1) / (n + 1) = m / (n + 1) := by
        have h1 : m + 1 = (n + 1) * (m / (n + 1)) + (m % (n + 1) + 1) := by
          have := Nat.div_add_mod m (n + 1)
          omega
        rw [h1, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hmod_succ_lt, Nat.add_zero]
      have hmod_succ : (m + 1) % (n + 1) = m % (n + 1) + 1 := by
        have h1 : m + 1 = (n + 1) * (m / (n + 1)) + (m % (n + 1) + 1) := by
          have := Nat.div_add_mod m (n + 1)
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_succ_lt]
      by_cases hclt : c.1 < m / (n + 1)
      · simp [sharpBoxesSpec, hclt, hdiv_succ]
      · by_cases hceq : c.1 = m / (n + 1)
        · have hclk : sharpClock n k c m = true := by simp [sharpClock, hceq]
          have hms_ne : m % (n + 1) + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [sharpBoxesSpec, hceq, lt_self_iff_false, ↓reduceIte, hclk, Bool.not_true,
            Bool.false_or, hdiv_succ, hmod_succ, hms_ne, Nat.add_sub_cancel]
          by_cases hm0 : m % (n + 1) = 0
          · cases b <;> simp [hm0]
          · cases b
            · simp [hm0]
            · simp only [hm0, ↓reduceIte, Bool.true_eq_false, Bool.bne_true]
              rw [Bool.eq_iff_iff]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                decide_eq_false_iff_not]
              omega
        · have hclk : sharpClock n k c m = false := by
            simp [sharpClock, hnotge, Ne.symm hceq]
          simp [sharpBoxesSpec, hclt, hceq, hclk, hdiv_succ]

private theorem sharpMGSys_boxesAt_ge_all_false (n k : ℕ) {m : ℕ} (hm : k * (n + 1) ≤ m)
    (i : Fin n) (c : Fin k) (b : Bool) :
    (sharpMGSys n k).boxesAt (sharpClock n k) m i c b = false := by
  have hbase : (sharpMGSys n k).boxesAt (sharpClock n k) (k * (n + 1)) i c b = false := by
    rw [sharpMGSys_boxesAt n k (k * (n + 1)) le_rfl]
    have hdiv : k * (n + 1) / (n + 1) = k := Nat.mul_div_cancel k (Nat.succ_pos n)
    simp [sharpBoxesSpec, hdiv, c.2]
  exact (sharpMGSys n k).boxesAt_false_of_false (sharpClock n k) i c b hm hbase

private theorem sharpMGSys_val_ge_false (n k : ℕ) {m : ℕ} (hm : k * (n + 1) ≤ m) (v : Fin n) :
    (sharpMGSys n k).val (sharpClock n k) m v = false := by
  have hboxes : (sharpMGSys n k).boxesAt (sharpClock n k) m = fun _ _ _ => false := by
    funext i c b
    exact sharpMGSys_boxesAt_ge_all_false n k hm i c b
  have hnone : firstFin k (fun _ => anyFin n (fun _ => false)) = none :=
    firstFin_eq_none fun _ => anyFin_eq_false fun _ => rfl
  rw [MGSys.val, hboxes]
  simp only [sharpMGSys, hnone]

/-- **General Parameterwise Sharpness of `MGSys.sharpBound`.**
For *every* `(n, k) : ℕ × ℕ`, the explicit system `sharpMGSys n k` evaluated on
the infinite clock family `sharpClock n k` attains
`activeChanges = sharpBound n k = if n = 0 then 0 else k * (n + 1)` at every
horizon `N ≥ sharpBound n k`. -/
theorem mgsys_attains_sharp_bound (n k : ℕ) :
    (∀ c : Fin k, MSys.IsInfinite (sharpClock n k c)) ∧
    ∀ N, MGSys.sharpBound n k ≤ N →
      (sharpMGSys n k).activeChanges (sharpClock n k) N = MGSys.sharpBound n k := by
  refine ⟨isInfinite_sharpClock n k, fun N hN => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp [MGSys.sharpBound, (sharpMGSys 0 k).card_activeChanges_eq_zero_of_isEmpty_vert]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hbound : MGSys.sharpBound n k = k * (n + 1) := by simp [MGSys.sharpBound, hn]
    rw [hbound] at hN ⊢
    have hval_lt : ∀ {m : ℕ}, m < k * (n + 1) → ∀ v : Fin n,
        (sharpMGSys n k).val (sharpClock n k) m v =
          if m % (n + 1) = 0 then false else decide (v.1 = m % (n + 1) - 1) := by
      intro m hm v
      unfold MGSys.val
      rw [sharpMGSys_boxesAt n k m (Nat.le_of_lt hm)]
      exact sharpMGSys_f_spec hm v
    unfold MGSys.activeChanges
    trans (Finset.range (k * (n + 1))).card
    · congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, v, hv⟩
        by_contra hge
        have hm : k * (n + 1) ≤ m := Nat.le_of_not_lt hge
        have h1 := sharpMGSys_val_ge_false n k hm v
        have h2 := sharpMGSys_val_ge_false n k (Nat.le_succ_of_le hm) v
        exact hv (by rw [h1, h2])
      · intro hm
        refine ⟨lt_of_lt_of_le hm hN, ?_⟩
        have hmod_lt : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
        by_cases hmod0 : m % (n + 1) = 0
        · refine ⟨⟨0, hn_pos⟩, ?_⟩
          have hm1 : m + 1 < k * (n + 1) := by
            have := Nat.div_add_mod m (n + 1)
            have hdiv : m / (n + 1) + 1 ≤ k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hm
            nlinarith
          have hms : (m + 1) % (n + 1) = 1 := by
            have h1 : m + 1 = (n + 1) * (m / (n + 1)) + 1 := by
              have := Nat.div_add_mod m (n + 1); omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hval_lt hm, hval_lt hm1, hmod0, hms]
          simp
        · by_cases hwrap : m % (n + 1) = n
          · refine ⟨⟨n - 1, by omega⟩, ?_⟩
            have hcurr : (sharpMGSys n k).val (sharpClock n k) m ⟨n - 1, by omega⟩ = true := by
              rw [hval_lt hm, hwrap]
              simp [hn]
            have hnext : (sharpMGSys n k).val (sharpClock n k) (m + 1) ⟨n - 1, by omega⟩ = false := by
              by_cases hm1 : m + 1 < k * (n + 1)
              · have hms : (m + 1) % (n + 1) = 0 := by
                  have h1 : m + 1 = (m / (n + 1) + 1) * (n + 1) := by
                    have := Nat.div_add_mod m (n + 1); nlinarith
                  rw [h1, Nat.mul_mod_left]
                rw [hval_lt hm1, hms]
                rfl
              · exact sharpMGSys_val_ge_false n k (by omega) ⟨n - 1, by omega⟩
            rw [hcurr, hnext]
            exact Bool.false_ne_true
          · refine ⟨⟨m % (n + 1) - 1, by omega⟩, ?_⟩
            have hmod_le : m % (n + 1) + 1 ≤ n := by omega
            have hm1 : m + 1 < k * (n + 1) := by
              have := Nat.div_add_mod m (n + 1)
              have hdiv : m / (n + 1) + 1 ≤ k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hm
              nlinarith
            have hms : (m + 1) % (n + 1) = m % (n + 1) + 1 := by
              have h1 : m + 1 = (n + 1) * (m / (n + 1)) + (m % (n + 1) + 1) := by
                have := Nat.div_add_mod m (n + 1); omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hval_lt hm, hval_lt hm1, hms]
            simp only [hmod0, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, decide_true,
              ne_eq, decide_eq_true_eq]
            omega
    · exact Finset.card_range _

/-! ### Maintained Concrete Kernel-Checked `MGSys` Witnesses -/

/-- **2-Vertex, 2-Clock Witness (`6 = 2 * (2 + 1) < 2 * 2 * 2 = 8`).**
Direct kernel-checked evidence that `(sharpMGSys 2 2, sharpClock 2 2)` attains
the sharp ceiling `6` across trace `00 → 10 → 01 → 00 → 10 → 01 → 00`. -/
theorem mgsys_twoVert_twoClock_attains_six :
    (sharpMGSys 2 2).activeChanges (sharpClock 2 2) 6 = 6 ∧
    (∀ m : Fin 7,
      ((sharpMGSys 2 2).val (sharpClock 2 2) m.1 0,
        (sharpMGSys 2 2).val (sharpClock 2 2) m.1 1) =
        match m.1 with
        | 0 => (false, false)
        | 1 => (true, false)
        | 2 => (false, true)
        | 3 => (false, false)
        | 4 => (true, false)
        | 5 => (false, true)
        | _ => (false, false)) := by
  exact ⟨by decide, by decide⟩

/-- **3-Vertex, 2-Clock Witness (`8 = 2 * (3 + 1) < 2 * 3 * 2 = 12`).**
Direct kernel-checked evidence for `(n, k) = (3, 2)`. -/
theorem mgsys_threeVert_twoClock_attains_eight :
    (sharpMGSys 3 2).activeChanges (sharpClock 3 2) 8 = 8 := by
  decide

/-- Disjoint even/odd clock family on `Bool`. -/
def evenOddClock : Bool → Clock
  | false => fun m => decide (m % 2 = 0)
  | true => fun m => decide (m % 2 = 1)

/-- 1-vertex 2-clock `MGSys`: XOR of all four boxed-literal survival bits. -/
def parityBoxMGSys : MGSys Unit Bool where
  f _ boxes :=
    boxes () false false ^^ boxes () false true ^^ boxes () true false ^^ boxes () true true

/-- **1-Vertex, 2-Clock Attainment (`4 = 2 * (1 + 1) = 2 * 1 * 2`).**
On `|V| = 1, |C| = 2` with disjoint clocks `evenOddClock`, `parityBoxMGSys`
flips 4 times (`0 → 1 → 0 → 0 → 1 → 0`), attaining the sharp ceiling
`2 * (1 + 1) = 4` (doubling both `MSys`'s per-vertex cap `2` and single-clock
`GSys`'s ceiling `|V| + 1 = 2`). -/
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
