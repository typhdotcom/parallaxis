module

public import Parallaxis.Repair

/-!
# Repair on periodic reference cycles

Read a cycle on its periodic lift to the naturals. A period constrains the
twist word and the edge clocks jointly. Costs count failed erased equations.
-/

@[expose] public section

namespace Parallaxis.Repair.Cycle

open Finset

variable {k r : ℕ} {t : ℕ → Prop} {w : ℕ → ℕ → Prop}

def Repeats {α : Type*} (f : ℕ → α) (k : ℕ) := ∀ i, f (i + k) = f i

noncomputable def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
@[simp] theorem bit_no {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit, h]

noncomputable def count (p : ℕ → Prop) (n : ℕ) := ∑ i ∈ range n, bit (p i)

@[simp] theorem count_zero (p : ℕ → Prop) : count p 0 = 0 := by simp [count]

theorem count_succ (p : ℕ → Prop) (n : ℕ) :
    count p (n + 1) = count p n + bit (p n) := sum_range_succ _ _

theorem count_mono (p : ℕ → Prop) : Monotone (count p) :=
  monotone_nat_of_le_succ fun i => by rw [count_succ]; omega

theorem count_shift (ht : Repeats t k) (i : ℕ) :
    count t (i + k) = count t i + count t k := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add, count_succ, ih, ht, count_succ]; omega

theorem count_laps (ht : Repeats t k) (m : ℕ) :
    count t (m * k) = m * count t k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, count_shift ht, ih, Nat.succ_mul]

theorem near_count (i n : ℕ) :
    Near Nat.succ t n i ↔ count t i < count t (i + n) := by
  induction n generalizing i with
  | zero => simp [Near]
  | succ n ih =>
    rw [Near, ih, ← Nat.add_assoc, Nat.add_right_comm i n 1, count_succ]
    have m := count_mono t (Nat.le_add_right (i + 1) n)
    rw [count_succ] at m
    by_cases h : t i <;> simp [h] at *
    omega

theorem lap_near (ht : Repeats t k) (pos : 0 < count t k) (i : ℕ) :
    Near Nat.succ t k i := by rw [near_count, count_shift ht]; omega

theorem survives_repeats (ht : Repeats t k) (hw : Repeats w k) :
    Repeats (survives Nat.succ t w) k := by
  have eq (n i : ℕ) : flip Nat.succ t w n (i + k) = flip Nat.succ t w n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [flip, flip, ht, hw, ih, ← Nat.succ_add, ih]
  intro i
  simp only [survives, dies, eq]

theorem broken_repeats (ht : Repeats t k) (hw : Repeats w k) :
    Repeats (Broken Nat.succ t w) k := by
  have h := survives_repeats ht hw
  intro i
  have e (j : ℕ) : dies Nat.succ t w (j + k) ↔ dies Nat.succ t w j :=
    not_iff_not.mp (Iff.of_eq (h j))
  simp only [Broken, ht i, ← Nat.succ_add, e]

noncomputable def cost (t : ℕ → Prop) (w : ℕ → ℕ → Prop) := count (Broken Nat.succ t w)

def kept (t s : ℕ → Prop) (i : ℕ) := t i ∧ s i

/-- Each surviving twist removes two failures. The endpoint terms account
for cutting a cycle anywhere, including inside an untwisted run. -/
theorem balance (hf : Fair w) (t : ℕ → Prop) (n : ℕ) :
    let s := survives Nat.succ t w
    cost t w n + 2 * count (kept t s) n + bit (s n) = count t n + bit (s 0) := by
  intro s
  have localEq (i : ℕ) :
      bit (Broken Nat.succ t w i) + 2 * bit (kept t s i) + bit (s (i + 1)) =
        bit (t i) + bit (s i) := by
    rw [broken_iff _ _ _ hf]
    have a := follow Nat.succ t w hf i
    have b := independent Nat.succ t w hf i
    unfold kept
    dsimp only [s, survives]
    by_cases ht : t i <;> by_cases x : dies Nat.succ t w i <;>
      by_cases y : dies Nat.succ t w (i + 1) <;> simp [ht, x, y] at *
  unfold cost
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_succ, count_succ, count_succ]
    have := localEq n
    omega

theorem residual (ht : Repeats t k) (hw : Repeats w k) (hf : Fair w) :
    cost t w k + 2 * count (kept t (survives Nat.succ t w)) k = count t k := by
  have h := balance hf t k
  have e := survives_repeats ht hw 0
  simp only [zero_add] at e
  simpa only [e, Nat.add_right_cancel_iff] using h

theorem lower (ht : Repeats t k) (hw : Repeats w k) (hf : Fair w) (m : ℕ) :
    m * (count t k % 2) ≤ cost t w (m * k) := by
  unfold cost
  rw [count_laps (broken_repeats ht hw)]
  apply Nat.mul_le_mul_left
  have := residual ht hw hf
  unfold cost at this
  omega

/-- Select alternating twists, beginning with the second, resetting the
phase at each block boundary. An odd block leaves one unpaired twist. -/
def pick (t : ℕ → Prop) (k i : ℕ) : Prop := count t i % count t k % 2 = 1

theorem pick_repeats (ht : Repeats t k) : Repeats (pick t k) k := by
  intro i
  simp only [pick, count_shift ht, Nat.add_mod_right]

theorem pick_allowed (ht : Repeats t k) (pos : 0 < count t k) :
    Allowed Nat.succ t (pick t k) k where
  copy i hi := by simp [pick, count_succ, hi]
  sep i hi := by
    simp only [pick, count_succ, bit_yes hi]
    rw [← Nat.mod_add_mod]
    have h := Nat.mod_lt (count t i) pos
    by_cases eq : count t i % count t k + 1 = count t k
    · rw [eq, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (show count t i % count t k + 1 < count t k by omega)]; omega
  reach i _ := ⟨k, lap_near ht pos i⟩
  budget i _ _ := lap_near ht pos _

theorem pick_count (t : ℕ → Prop) (k : ℕ) :
    count (kept t (pick t k)) k = count t k / 2 := by
  suffices ∀ n ≤ k, count (kept t (pick t k)) n = count t n / 2 from this k le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_succ, ih (by omega), count_succ]
    by_cases h : t n
    · have le := count_mono t hn
      rw [count_succ, bit_yes h] at le
      simp only [kept, h, true_and, pick, Nat.mod_eq_of_lt (show count t n < count t k by omega)]
      by_cases e : count t n % 2 = 1 <;> simp [e] <;> omega
    · simp [kept, h]

theorem schedule_repeats {s : ℕ → Prop} (ht : Repeats t k) (hs : Repeats s k) (D : ℕ) :
    Repeats (schedule t s D) k := by
  intro i
  funext n
  rw [schedule, schedule, ht, hs]

/-- Exact optimum under the joint period constraint, including zero twists.
The same two clocks achieve the optimum for every number of repetitions. -/
theorem periodic_optimum (ht : Repeats t k) :
    ∃ s, let v := schedule t s k
         Repeats v k ∧ Fair v ∧ Cap v k ∧
         ∀ m, cost t v (m * k) = m * (count t k % 2) ∧
           ∀ u, Repeats u k → Fair u → cost t v (m * k) ≤ cost t u (m * k) := by
  refine ⟨pick t k, ?_⟩
  let v := schedule t (pick t k) k
  have hw : Repeats v k := schedule_repeats ht (pick_repeats ht) k
  have hf : Fair v := schedule_fair _ _ _
  have e : cost t v k = count t k % 2 := by
    have h := residual ht hw hf
    by_cases pos : 0 < count t k
    · have he : survives Nat.succ t v = pick t k := realize_survivors (pick_allowed ht pos)
      rw [he, pick_count] at h
      omega
    · omega
  refine ⟨hw, hf, schedule_cap _ _ _, fun m => ?_⟩
  have eq : cost t v (m * k) = m * (count t k % 2) :=
    (count_laps (broken_repeats ht hw) m).trans (congrArg (m * ·) e)
  exact ⟨eq, fun _ hu fair => eq.le.trans (lower ht hu fair m)⟩

/-- An odd total twist count forbids trading away both period and failures. -/
theorem odd_tradeoff (ht : Repeats t k) (hw : Repeats w k) (hf : Fair w)
    (odd : count t (r * k) % 2 = 1) :
    r % 2 = 1 ∧ r ≤ cost t w (r * k) ∧ r * k ≤ cost t w (r * k) * k := by
  rw [count_laps ht, Nat.mul_mod] at odd
  have e : r % 2 = 1 ∧ count t k % 2 = 1 := by
    have a : r % 2 = 0 ∨ r % 2 = 1 := by omega
    have b : count t k % 2 = 0 ∨ count t k % 2 = 1 := by omega
    rcases a with h | h <;> rcases b with j | j <;> simp_all
  have le := lower ht hw hf r
  rw [e.2, Nat.mul_one] at le
  exact ⟨e.1, le, Nat.mul_le_mul_right k le⟩

/-- Under one shared fair clock every twist contributes a failure. -/
theorem shared_cost (ht : Repeats t k) (hf : Fair w) (sync : ∀ i j n, w i n ↔ w j n) :
    cost t w k = count t k := by
  have hw : Repeats w k := fun _ => funext fun n => propext (sync _ _ n)
  have e : count (kept t (survives Nat.succ t w)) k = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply bit_no
    exact fun h => h.2 (shared (next := Nat.succ) w hf sync i h.1)
  simpa only [e, mul_zero, add_zero] using residual ht hw hf

/-- The complete delay versus residual decision problem reduces to a
periodic survivor set. Each kept twist buys two equations and its forward
gap must fit the budget. -/
theorem budget_frontier (ht : Repeats t k) (D B : ℕ) :
    (∃ v, Repeats v k ∧ Fair v ∧ Cap v D ∧ cost t v k ≤ B) ↔
      ∃ s, Repeats s k ∧ Allowed Nat.succ t s D ∧ count t k ≤ B + 2 * count (kept t s) k := by
  constructor
  · rintro ⟨v, hv, hf, hc, bound⟩
    exact ⟨_, survives_repeats ht hv, necessary _ _ _ hf hc,
      (residual ht hv hf).symm.le.trans (Nat.add_le_add_right bound _)⟩
  · rintro ⟨s, hs, a, bound⟩
    have hv := schedule_repeats ht hs D
    have hf := schedule_fair t s D
    have e := residual ht hv hf
    rw [realize_survivors a] at e
    exact ⟨_, hv, hf, schedule_cap t s D, by omega⟩

end Parallaxis.Repair.Cycle
