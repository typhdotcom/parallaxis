import Parallaxis.Basic

/-!
# The Multi-Clock Interval Law and Infinite-Clock Consensus

Every boxed literal on every clock `W (S.clk e)` dies at most once, regardless
of how sparse, finite, or desynchronized the clock family `W : C → Clock` is.

From that single monotonicity fact we obtain:
1. **`MSys.val_eq_interval`**: for every vertex `v`, its truth trace is
   `S.ν v ^^ decide (S.lo W v ≤ n ∧ (n : ℕ∞) < S.hi W v)`.
2. **`MSys.card_changes_le_two`**: every vertex flips at most twice on any horizon.
3. **`MSys.card_activeChanges_le_two_mul`**: across all `|V|` vertices, the
   total number of active state-change levels is at most `2 * |V|`, independent
   of the number of clocks `C` and independent of clock-stall gaps.
4. **`MSys.eventually_eq_limit`**: every multi-clock `MSys` eventually stabilizes
   to `S.limit W v = S.ν v ^^ decide (S.lo W v ≠ ⊤ ∧ S.hi W v = ⊤)`.
5. **`MSys.infinite_clock_consensus`** and **`MSys.opposite_verdicts_forces_bounded`**:
   no two infinite clocks—even completely disjoint ones—can ever render opposite
   provability verdicts on any vertex; opposite verdicts force the dissenting
   clock to lie entirely inside the finite pre-limit region.
-/

namespace Parallaxis

namespace MSys

variable {V E C : Type*} [Fintype E] [DecidableEq V]

theorem decide_xor_decide_eq_true (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P ^^ decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases P <;> by_cases Q <;> simp [*]

theorem val_eq (S : MSys V E C) (W : C → Clock) (n : ℕ) (v : V) :
    S.val W n v = (S.ν v ^^ decide (∀ e, S.src e = v →
      (S.a e ^^ decide (S.boxAt W e n)) = true)) := by
  unfold val evalAt
  congr 1
  apply decide_eq_decide.mpr
  refine forall₂_congr fun e _ => ?_
  have hb : S.boxesAt W n e = decide (S.boxAt W e n) := by
    cases h : S.boxesAt W n e
    · symm; rw [decide_eq_false_iff_not, ← S.boxesAt_eq_true_iff W e n, h]; simp
    · symm; rw [decide_eq_true_iff, ← S.boxesAt_eq_true_iff W e n]; exact h
  rw [hb]

theorem val_eq_of_iff (S : MSys V E C) (W : C → Clock) {n : ℕ} {v : V} {P : Prop} [Decidable P]
    (h : (∀ e, S.src e = v → (S.a e ^^ decide (S.boxAt W e n)) = true) ↔ P) :
    S.val W n v = (S.ν v ^^ decide P) := by
  rw [val_eq]
  simp only [h]

theorem boxAt_zero (S : MSys V E C) (W : C → Clock) (e : E) : S.boxAt W e 0 :=
  fun _ hm => absurd hm (Nat.not_lt_zero _)

theorem boxAt_succ (S : MSys V E C) (W : C → Clock) (e : E) (n : ℕ) :
    S.boxAt W e (n + 1) ↔ S.boxAt W e n ∧ (W (S.clk e) n = true → S.lit W e n) := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), fun hw => h n (by omega) hw⟩
  · rintro ⟨h, h'⟩ m hm hw
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact h m hm hw
    · exact h' hw

theorem boxAt_anti (S : MSys V E C) (W : C → Clock) (e : E) {m n : ℕ} (hmn : m ≤ n) :
    S.boxAt W e n → S.boxAt W e m :=
  fun h k hk => h k (lt_of_lt_of_le hk hmn)

/-- Death time of edge `e` on its clock `W (S.clk e)`: the first level at which
its box fails (`⊤` if it never fails). -/
noncomputable def death (S : MSys V E C) (W : C → Clock) (e : E) : ℕ∞ := by
  classical
  exact if h : ∃ m, W (S.clk e) m = true ∧ ¬ S.lit W e m
        then ((Nat.find h + 1 : ℕ) : ℕ∞) else ⊤

theorem boxAt_iff_lt_death (S : MSys V E C) (W : C → Clock) (e : E) (n : ℕ) :
    S.boxAt W e n ↔ (n : ℕ∞) < S.death W e := by
  classical
  unfold death
  split_ifs with h
  · rw [Nat.cast_lt]
    constructor
    · intro hb
      by_contra hn
      have hspec := Nat.find_spec h
      exact hspec.2 (hb _ (by omega) hspec.1)
    · intro hn m hm hw
      by_contra hnl
      have hmin := Nat.find_min h (m := m) (by omega)
      exact hmin ⟨hw, hnl⟩
  · push Not at h
    simp only [ENat.natCast_lt_top, iff_true]
    exact fun m _ hw => h m hw

/-- Lower endpoint of vertex `v`'s flip interval: the latest death among negated
boxed conjuncts (`a e = true`). -/
noncomputable def lo (S : MSys V E C) (W : C → Clock) (v : V) : ℕ∞ :=
  (Finset.univ.filter fun e => S.src e = v ∧ S.a e = true).sup (S.death W)

/-- Upper endpoint of vertex `v`'s flip interval: the earliest death among plain
boxed conjuncts (`a e = false`). -/
noncomputable def hi (S : MSys V E C) (W : C → Clock) (v : V) : ℕ∞ :=
  (Finset.univ.filter fun e => S.src e = v ∧ S.a e = false).inf (S.death W)

/-- **Multi-Clock Interval Law.** For any clock family `W : C → Clock`, every
sentence's truth trace is `ν v` xor the indicator of the half-open interval
`[lo W v, hi W v)`. -/
theorem val_eq_interval (S : MSys V E C) (W : C → Clock) (n : ℕ) (v : V) :
    S.val W n v = (S.ν v ^^ by classical exact decide (S.lo W v ≤ n ∧ (n : ℕ∞) < S.hi W v)) := by
  classical
  refine S.val_eq_of_iff W ?_
  simp only [lo, hi, Finset.sup_le_iff, Finset.lt_inf_iff (ENat.natCast_lt_top n),
    Finset.mem_filter, Finset.mem_univ, true_and, boxAt_iff_lt_death]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro e ⟨hs, ha⟩
      have he := h e hs
      rw [ha, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not] at he
      exact le_of_not_gt he
    · intro e ⟨hs, ha⟩
      have he := h e hs
      rw [ha, Bool.false_xor, decide_eq_true_iff] at he
      exact he
  · rintro ⟨hlo, hhi⟩ e hs
    cases ha : S.a e
    · simp only [Bool.false_xor, decide_eq_true_iff]
      exact hhi e ⟨hs, ha⟩
    · simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_lt_of_ge (hlo e ⟨hs, ha⟩)

/-- A vertex can only change value between `m` and `m + 1` when `m + 1` equals
either `lo W v` or `hi W v`. -/
theorem change_mem_endpoints (S : MSys V E C) (W : C → Clock) (v : V) (m : ℕ)
    (h : S.val W (m + 1) v ≠ S.val W m v) :
    S.lo W v = ((m + 1 : ℕ) : ℕ∞) ∨ S.hi W v = ((m + 1 : ℕ) : ℕ∞) := by
  classical
  rw [val_eq_interval, val_eq_interval] at h
  have hne : decide (S.lo W v ≤ ((m + 1 : ℕ) : ℕ∞) ∧ ((m + 1 : ℕ) : ℕ∞) < S.hi W v) ≠
      decide (S.lo W v ≤ (m : ℕ∞) ∧ (m : ℕ∞) < S.hi W v) := by
    intro heq
    exact h (by rw [heq])
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hlo_ne, hhi_ne⟩
  apply hne
  congr 1
  apply propext
  have hlo_iff : S.lo W v ≤ ((m + 1 : ℕ) : ℕ∞) ↔ S.lo W v ≤ (m : ℕ∞) := by
    constructor
    · intro hle
      have hlt : S.lo W v < ((m + 1 : ℕ) : ℕ∞) := lt_of_le_of_ne hle hlo_ne
      cases hlo : S.lo W v with
      | top => simp [hlo] at hlt
      | coe k =>
        rw [hlo] at hlt
        rw [Nat.cast_lt] at hlt
        exact_mod_cast Nat.le_of_lt_succ hlt
    · intro hle
      exact le_trans hle (by exact_mod_cast Nat.le_succ m)
  have hhi_iff : ((m + 1 : ℕ) : ℕ∞) < S.hi W v ↔ (m : ℕ∞) < S.hi W v := by
    constructor
    · intro hlt
      exact lt_of_le_of_lt (by exact_mod_cast Nat.le_succ m) hlt
    · intro hlt
      cases hhi : S.hi W v with
      | top => exact ENat.natCast_lt_top _
      | coe k =>
        rw [hhi] at hlt hhi_ne
        rw [Nat.cast_lt] at hlt
        have hk : k ≠ m + 1 := fun heq => hhi_ne (by rw [heq])
        exact_mod_cast (by omega : m + 1 < k)
  exact and_congr hlo_iff hhi_iff

private def enatPredSet (x : ℕ∞) : Finset ℕ :=
  if x = ⊤ ∨ x = 0 then ∅ else {x.toNat - 1}

private theorem card_enatPredSet_le_one (x : ℕ∞) : (enatPredSet x).card ≤ 1 := by
  unfold enatPredSet
  split_ifs <;> simp

private theorem mem_enatPredSet_of_eq_succ {x : ℕ∞} {m : ℕ} (h : x = ((m + 1 : ℕ) : ℕ∞)) :
    m ∈ enatPredSet x := by
  rw [h]
  unfold enatPredSet
  simp only [ENat.natCast_ne_top, Nat.cast_eq_zero, Nat.add_one_ne_zero, or_self, ↓reduceIte,
    ENat.toNat_natCast, Finset.mem_singleton]
  omega

/-- **Per-vertex flip bound.** Every vertex in a multi-clock `MSys` changes
value at most twice on any horizon `N`, regardless of how many clocks interact. -/
theorem card_changes_le_two (S : MSys V E C) (W : C → Clock) (v : V) (N : ℕ) :
    ((Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v).card ≤ 2 := by
  classical
  let s : Finset ℕ := enatPredSet (S.lo W v) ∪ enatPredSet (S.hi W v)
  have hsub : ((Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v) ⊆ s := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases change_mem_endpoints S W v m hm.2 with hlo | hhi
    · exact Finset.mem_union_left _ (mem_enatPredSet_of_eq_succ hlo)
    · exact Finset.mem_union_right _ (mem_enatPredSet_of_eq_succ hhi)
  have hcard : s.card ≤ 2 := by
    have h1 := card_enatPredSet_le_one (S.lo W v)
    have h2 := card_enatPredSet_le_one (S.hi W v)
    exact le_trans (Finset.card_union_le _ _) (by omega)
  exact le_trans (Finset.card_le_card hsub) hcard

/-- Count of active state-change levels below `N`: levels `m < N` at which at
least one vertex changes value between `m` and `m + 1`. -/
def activeChanges [Fintype V] (S : MSys V E C) (W : C → Clock) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun m => ∃ v : V, S.val W (m + 1) v ≠ S.val W m v).card

/-- **Global active-change cap.** Across all `|V|` vertices, the total number
of levels at which *any* vertex changes value is at most `2 * |V|`, independent
of the number of clocks `C` and independent of clock-stall gaps. -/
theorem card_activeChanges_le_two_mul [Fintype V] (S : MSys V E C) (W : C → Clock) (N : ℕ) :
    ((Finset.range N).filter fun m => ∃ v : V, S.val W (m + 1) v ≠ S.val W m v).card ≤
      2 * Fintype.card V := by
  classical
  have hsub :
      ((Finset.range N).filter fun m => ∃ v : V, S.val W (m + 1) v ≠ S.val W m v) ⊆
        Finset.univ.biUnion (fun v : V =>
          (Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨v, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hm.1, hv⟩⟩
  calc
    ((Finset.range N).filter fun m => ∃ v : V, S.val W (m + 1) v ≠ S.val W m v).card
        ≤ (Finset.univ.biUnion (fun v : V =>
            (Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v : V, ((Finset.range N).filter fun m => S.val W (m + 1) v ≠ S.val W m v).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ => card_changes_le_two S W v N
    _ = 2 * Fintype.card V := by simp [mul_comm]

/-- Asymptotic limit truth value of vertex `v` under clock family `W`. -/
noncomputable def limit (S : MSys V E C) (W : C → Clock) (v : V) : Bool := by
  classical
  exact S.ν v ^^ decide (S.lo W v ≠ ⊤ ∧ S.hi W v = ⊤)

/-- Every vertex stabilizes to `S.limit W v` past its finite endpoints. -/
theorem eventually_eq_limit_vertex (S : MSys V E C) (W : C → Clock) (v : V) :
    ∃ N : ℕ, ∀ n ≥ N, S.val W n v = S.limit W v := by
  classical
  let N : ℕ := (S.lo W v).toNat + (S.hi W v).toNat
  refine ⟨N, fun n hn => ?_⟩
  rw [val_eq_interval, limit]
  congr 1
  congr 1
  apply propext
  have hlo : S.lo W v ≤ (n : ℕ∞) ↔ S.lo W v ≠ ⊤ := by
    cases h : S.lo W v with
    | top => simp
    | coe k =>
      simp only [ne_eq, ENat.natCast_ne_top, not_false_eq_true, iff_true]
      have hk : k ≤ N := by dsimp [N]; rw [h]; simp
      exact_mod_cast le_trans hk hn
  have hhi : (n : ℕ∞) < S.hi W v ↔ S.hi W v = ⊤ := by
    cases h : S.hi W v with
    | top => simp
    | coe k =>
      simp only [ENat.natCast_ne_top, iff_false, not_lt]
      have hk : k ≤ N := by dsimp [N]; rw [h]; simp
      exact_mod_cast le_trans hk hn
  exact and_congr hlo hhi

/-- Every finite multi-clock `MSys` eventually stabilizes globally. -/
theorem eventually_eq_limit [Fintype V] (S : MSys V E C) (W : C → Clock) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : V, S.val W n v = S.limit W v := by
  classical
  choose f hf using fun v : V => eventually_eq_limit_vertex S W v
  refine ⟨Finset.univ.sup f, fun n hn v => ?_⟩
  exact hf v n (le_trans (Finset.le_sup (Finset.mem_univ v)) hn)

/-- A clock is infinite (cofinally active) if it ticks at arbitrarily large levels. -/
def IsInfinite (K : Clock) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, K m = true

/-- A clock is bounded (finite) if it stops ticking past some level. -/
def IsBounded (K : Clock) : Prop :=
  ∃ N : ℕ, ∀ m ≥ N, K m = false

theorem isBounded_iff_not_isInfinite (K : Clock) : IsBounded K ↔ ¬ IsInfinite K := by
  unfold IsBounded IsInfinite
  push Not
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun m hm => by simp [hN m hm]⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun m hm => Bool.eq_false_iff.mpr (hN m hm)⟩

/-- Vertex `v` is provable under clock `K` if it holds at every `K`-visible level. -/
def Provable (S : MSys V E C) (W : C → Clock) (K : Clock) (v : V) : Prop :=
  ∀ m, K m = true → S.val W m v = true

/-- Vertex `v` is refutable under clock `K` if it fails at every `K`-visible level. -/
def Refutable (S : MSys V E C) (W : C → Clock) (K : Clock) (v : V) : Prop :=
  ∀ m, K m = true → S.val W m v = false

/-- A vertex `v` is a hole for clock `K` if it is true in the limit yet unprovable under `K`. -/
def IsHole (S : MSys V E C) (W : C → Clock) (K : Clock) (v : V) : Prop :=
  S.limit W v = true ∧ ¬ S.Provable W K v

/-- **Disjoint Infinite-Clock Consensus.** No two infinite clocks—even completely
disjoint ones (`∀ m, ¬ (K₀ m = true ∧ K₁ m = true)`)—can ever render opposite
provability verdicts on any vertex of a multi-clock `MSys`. -/
theorem infinite_clock_consensus (S : MSys V E C) (W : C → Clock) {K₀ K₁ : Clock}
    (h₀ : IsInfinite K₀) (h₁ : IsInfinite K₁) (v : V) :
    ¬ (S.Provable W K₀ v ∧ S.Refutable W K₁ v) := by
  rintro ⟨hp, hr⟩
  obtain ⟨N, hN⟩ := eventually_eq_limit_vertex S W v
  obtain ⟨m₀, hm₀, hk₀⟩ := h₀ N
  obtain ⟨m₁, hm₁, hk₁⟩ := h₁ N
  have ht : S.limit W v = true := by rw [← hN m₀ hm₀]; exact hp m₀ hk₀
  have hf : S.limit W v = false := by rw [← hN m₁ hm₁]; exact hr m₁ hk₁
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- **Opposite-Verdict Finiteness Criterion.** Whenever clock `K₀` proves `v`
and clock `K₁` refutes `v`, whichever clock disagrees with `S.limit W v` must
be bounded (finite), lying entirely inside the pre-limit transient region. -/
theorem opposite_verdicts_forces_bounded (S : MSys V E C) (W : C → Clock) {K₀ K₁ : Clock}
    {v : V} (hp : S.Provable W K₀ v) (hr : S.Refutable W K₁ v) :
    IsBounded K₀ ∨ IsBounded K₁ := by
  obtain ⟨N, hN⟩ := eventually_eq_limit_vertex S W v
  cases hlim : S.limit W v
  · left
    refine ⟨N, fun m hm => ?_⟩
    by_contra hne
    have hk : K₀ m = true := Bool.eq_true_of_not_eq_false hne
    have hval := hp m hk
    rw [hN m hm, hlim] at hval
    exact Bool.noConfusion hval
  · right
    refine ⟨N, fun m hm => ?_⟩
    by_contra hne
    have hk : K₁ m = true := Bool.eq_true_of_not_eq_false hne
    have hval := hr m hk
    rw [hN m hm, hlim] at hval
    exact Bool.noConfusion hval

end MSys

end Parallaxis
