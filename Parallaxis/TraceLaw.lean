module

public import Parallaxis.Fork

/-!
# A modal criterion for all finite Gödel traces

On finite ruler-locked frames, the crossed instances below are equivalent to
realizing every bit string at consecutive positive ranks below each world.
-/

@[expose] public section

namespace Parallaxis.Heyting

open HFm

/-- The k-th iterated box of falsity paired with negation of the *first* test.
At k = 1 this is the boxed excluded-middle implication at falsity. -/
def crossed (k : ℕ) : HFm :=
  .imp (.boxI (.or (iterBoxI k) (.neg (.boxI .bot)))) (iterBoxI (k + 1))

namespace HFrame

variable {W : Type*} (F : HFrame W)

def Crossed : Prop := ∀ k, 0 < k → ∀ w, Holds F w (crossed k)

variable [Fintype W]

/-- Every immediately preceding positive rank offers both Gödel values. -/
def Splits : Prop :=
  ∀ (w : W) (k : ℕ), 0 < k → F.rankI w = k + 1 → ∀ b : Bool,
    ∃ u, F.acc w u ∧ F.rankI u = k ∧ ((toHSys goedelMSys).val F u () ↔ b = true)

/-- Read in descending rank order. The starting world is excluded. -/
def ReadsBelow (w : W) : List Bool → Prop
  | [] => True
  | b :: bs => ∃ u, F.acc w u ∧ F.rankI u + 1 = F.rankI w ∧
      ((toHSys goedelMSys).val F u () ↔ b = true) ∧ ReadsBelow u bs

def AllTraces : Prop :=
  ∀ w (bs : List Bool), bs.length < F.rankI w → F.ReadsBelow w bs

private theorem maximal_step (lock : F.HasRulerLock) (w : W) (k : ℕ) (r : F.rankI w = k + 1) :
    ∃ u, F.accC w u ∧ F.rankI u = k := by
  have bad : ¬ Holds F w (iterBoxC (k + 1)) := by
    rw [lock, F.holds_iterBoxI_iff, r]
    exact lt_irrefl _
  change ¬ ∀ u, F.accC w u → Holds F u (iterBoxC k) at bad
  push Not at bad
  obtain ⟨u, hu, low⟩ := bad
  rw [lock, F.holds_iterBoxI_iff] at low
  have lt := F.rankI_lt_of_acc hu.1
  exact ⟨u, hu, by omega⟩

theorem splits_of_crossed (lock : F.HasRulerLock) (law : F.Crossed) : F.Splits := by
  intro w k hk r b
  cases b with
  | true =>
    obtain ⟨u, hu, e⟩ := F.maximal_step lock w k r
    refine ⟨u, hu.1, e, ⟨fun _ => rfl, fun _ => ?_⟩⟩
    rw [goedel_iff_consistency]
    intro z hz h
    rw [hu.2 z hz] at h
    have := (F.holds_iterBoxI_iff u 1).mp h
    omega
  | false =>
    have miss : ¬ Holds F w (.boxI (.or (iterBoxI k) (.neg (.boxI .bot)))) := by
      intro h
      have := (F.holds_iterBoxI_iff w _).mp (law k hk w w (F.le_refl w) h)
      omega
    change ¬ ∀ u, F.acc w u → Holds F u (iterBoxI k) ∨ Holds F u (.neg (.boxI .bot)) at miss
    push Not at miss
    obtain ⟨u, hu, hlow, hg⟩ := miss
    rw [F.holds_iterBoxI_iff] at hlow
    have lt := F.rankI_lt_of_acc hu
    exact ⟨u, hu, by omega, by simp [goedel_iff_consistency, hg]⟩

theorem traces_of_splits (s : F.Splits) : F.AllTraces := by
  intro w bs
  induction bs generalizing w with
  | nil => exact fun _ => trivial
  | cons b bs ih =>
    intro h
    simp only [List.length_cons] at h
    obtain ⟨u, hu, e, v⟩ := s w (F.rankI w - 1) (by omega) (by omega) b
    exact ⟨u, hu, by omega, v, ih u (by omega)⟩

theorem crossed_of_traces (h : F.AllTraces) : F.Crossed := by
  intro k hk w x _ box
  apply (F.holds_iterBoxI_iff x _).mpr
  by_contra! high
  have reach (y : W) (hy : k < F.rankI y) :
      ∃ u, F.acc y u ∧ F.rankI u = k ∧ ¬ (toHSys goedelMSys).val F u () := by
    induction y using F.acc_wf.induction with
    | h y ih =>
      have rr := h y [false] (by simp; omega)
      obtain ⟨u, hu, e, g, _⟩ := rr
      by_cases he : F.rankI u = k
      · exact ⟨u, hu, he, fun t => Bool.false_ne_true (g.mp t)⟩
      · obtain ⟨v, hv, r, ng⟩ := ih u hu (by omega)
        exact ⟨v, F.acc_trans hu hv, r, ng⟩
  obtain ⟨u, hu, r, ng⟩ := reach x high
  rcases box u hu with low | g
  · have := (F.holds_iterBoxI_iff u _).mp low
    omega
  · exact ng ((goedel_iff_consistency F u).mpr g)

/-- Ruler lock supplies the true bit. The crossed disjunctions supply the
false bit. Together they characterize all finite consecutive traces. -/
theorem crossed_iff_allTraces (lock : F.HasRulerLock) :
    F.Crossed ↔ F.AllTraces :=
  ⟨fun h => F.traces_of_splits (F.splits_of_crossed lock h), F.crossed_of_traces⟩

/-- The same n positive ranks can realize every n-bit pattern. -/
def Universal (n : ℕ) : Prop :=
  ∀ bits : Fin n → Bool, ∃ r : Fin n → W,
    (∀ i, F.rankI (r i) = i.val + 1) ∧ (∀ i j, i < j → F.acc (r j) (r i)) ∧
    ∀ i, (toHSys goedelMSys).val F (r i) () ↔ bits i = true

/-- Two constant traces already require two worlds per positive rank and
a separate terminal. No ruler-lock assumption is needed. -/
theorem universal_lower [Nonempty W] {n : ℕ} (h : F.Universal n) :
    2 * n + 1 ≤ Fintype.card W := by
  obtain ⟨z, _, hz⟩ := F.acc_wf.has_min Set.univ Set.univ_nonempty
  have zr : F.rankI z = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    ((F.holds_iterBoxI_iff z 1).mp (fun u hu => hz u (Set.mem_univ u) hu)))
  choose r rank _ value using fun b : Bool => h (fun _ => b)
  let f : Fork.World (Fin n) → W
    | none => z
    | some (i, b) => r b i
  rw [← Fork.finite_size]
  apply Fintype.card_le_of_injective f
  rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) eq
  · rfl
  · have e : z = r c j := eq
    have := rank c j
    rw [← e, zr] at this
    omega
  · have e : r b i = z := eq
    have := rank b i
    rw [e, zr] at this
    omega
  · have e : r b i = r c j := eq
    have t := rank b i
    rw [e, rank] at t
    have same : j = i := Fin.ext (Nat.succ.inj t)
    subst j
    have bit := value b i
    rw [e, value] at bit
    have : c = b := Bool.eq_iff_iff.mpr bit
    rw [this]

end HFrame

namespace Fork

theorem finite_universal (N : ℕ) : (finiteFork N).frame.Universal N := by
  intro bits
  obtain ⟨r, hr, chain, v⟩ := finite_trace bits
  exact ⟨r, fun i => ((finiteFork N).rank (finite_full N) _).trans (hr i), chain, v⟩

/-- The crossed law at a given height can be witnessed by a single twin
that refines to the terminal there. -/
theorem Layout.crossed_of_target {α : Type} (D : Layout α) {i : α} (full : D.NoGaps)
    (ht : D.target i = none) (w : World α) : Holds D.frame w (crossed (D.idx i + 1)) := by
  intro x _ box
  apply (D.ruler full x _).mpr
  by_contra! high
  have hu : D.frame.acc x (some (i, false)) := high
  rcases box _ hu with h | h
  · exact (Nat.lt_irrefl _) ((D.ruler full _ _).mp h)
  · have g := (goedel_iff_consistency _ _).mpr h
    simp [D.goedel, ht] at g

theorem finite_crossed (N : ℕ) : (finiteFork N).frame.Crossed := by
  rintro (_ | k) hk w
  · omega
  by_cases h : k < N
  · exact (finiteFork N).crossed_of_target (i := ⟨k, h⟩) (finite_full N) rfl w
  · intro x _ _
    apply ((finiteFork N).ruler (finite_full N) x _).mpr
    cases x with
    | none => exact Nat.zero_lt_succ _
    | some x =>
      change x.1.val + 1 < k + 1 + 1
      omega

/-- With one pair per positive height, validity reads off the terminal
refinement exactly, provided there is a world above the pair. -/
theorem Layout.crossed_at {α : Type} (D : Layout α) (full : D.NoGaps)
    (inj : Function.Injective D.idx) (i : α) (tall : ∃ w, D.height w = D.idx i + 2) :
    (∀ w, Holds D.frame w (crossed (D.idx i + 1))) ↔ D.target i = none := by
  refine ⟨fun law => ?_, D.crossed_of_target full⟩
  by_contra ne
  obtain ⟨w, hw⟩ := tall
  have failure : ¬ Holds D.frame w (iterBoxI (D.idx i + 2)) := by
    rw [D.ruler full, hw]
    exact lt_irrefl _
  apply failure
  apply law w w (D.frame.le_refl w)
  intro u hu
  by_cases low : D.height u < D.idx i + 1
  · exact Or.inl ((D.ruler full _ _).mpr low)
  right
  rw [← goedel_iff_consistency]
  rcases u with _ | ⟨j, b⟩
  · exact (low (Nat.zero_lt_succ _)).elim
  · change D.idx j + 1 < D.height w at hu
    change ¬ D.idx j + 1 < D.idx i + 1 at low
    have e : j = i := inj (by omega)
    subst j
    exact (D.goedel i b).mpr (Or.inr ne)

theorem masked_crossed (free : ℕ → Bool) (n : ℕ) :
    (∀ w, Holds (masked free).frame w (crossed (n + 2))) ↔ free (n + 1) = true := by
  simpa [masked] using (masked free).crossed_at (masked_full free) Function.injective_id
    (n + 1) ⟨some (n + 2, true), rfl⟩

end Fork
end Parallaxis.Heyting
