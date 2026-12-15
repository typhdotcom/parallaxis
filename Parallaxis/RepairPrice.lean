module

public import Parallaxis.CycleRepair

/-!
# Period and first-tick prices of repair

The least period available when the odd twist word may vary is the
2-primary part of the cycle length. For a fixed nonzero even word,
the two perfect outcomes have separate sharp first-tick budgets.
-/

@[expose] public section

namespace Parallaxis.Repair.Cycle

variable {k r n : ℕ} {t : ℕ → Prop} {w : ℕ → ℕ → Prop}

/-- A period is allowed to divide the displayed block length. -/
def OddBlock (n k : ℕ) :=
  ∃ r t w, n = r * k ∧ Repeats t k ∧ Repeats w k ∧ Fair w ∧ count t n % 2 = 1

def pulse (k i : ℕ) := i % k = 0

theorem pulse_count (hk : 0 < k) : count (pulse k) k = 1 := by
  unfold count
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
  · simp [pulse]
  · intro i hi ne
    simp [pulse, Nat.mod_eq_of_lt (Finset.mem_range.mp hi), ne]

theorem odd_block_iff (hk : 0 < k) :
    OddBlock n k ↔ ∃ m, n = m * k ∧ m % 2 = 1 := by
  constructor
  · rintro ⟨m, t, v, rfl, ht, hv, hf, h⟩
    exact ⟨m, rfl, (odd_tradeoff ht hv hf h).1⟩
  · rintro ⟨m, rfl, odd⟩
    have ht : Repeats (pulse k) k := by intro i; simp [pulse]
    obtain ⟨s, hw, hf, _⟩ := periodic_optimum ht
    exact ⟨m, _, _, rfl, ht, hw, hf, by rw [count_laps ht, pulse_count hk, Nat.mul_one, odd]⟩

/-- Exact minimum across odd words. For a fixed input only its own periods
may be used. -/
theorem period_floor (hn : 0 < n) :
    IsLeast {k | 0 < k ∧ OddBlock n k} (2 ^ n.factorization 2) := by
  have pos : 0 < 2 ^ n.factorization 2 := by positivity
  constructor
  · refine ⟨pos, (odd_block_iff pos).mpr ⟨n / 2 ^ n.factorization 2, ?_, ?_⟩⟩
    · rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    · have h := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
      omega
  · rintro k ⟨hk, allowed⟩
    obtain ⟨m, e, odd⟩ := (odd_block_iff hk).mp allowed
    have nz : m ≠ 0 := by omega
    rw [e, Nat.factorization_mul nz hk.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ m by omega), zero_add]
    exact Nat.le_of_dvd hk (Nat.ordProj_dvd k 2)

theorem single_failure (ht : Repeats t k) (hw : Repeats w k) (hf : Fair w)
    (odd : count t (r * k) % 2 = 1) (one : cost t w (r * k) = 1) : r = 1 := by
  obtain ⟨a, b, _⟩ := odd_tradeoff ht hw hf odd
  omega

/-- The two phases are distinguished by survival at vertex zero. -/
def phase (t : ℕ → Prop) (b : Bool) (i : ℕ) := (count t i + b.toNat) % 2 = 1

theorem phase_repeats (ht : Repeats t k) (even : count t k % 2 = 0) (b : Bool) :
    Repeats (phase t b) k := by
  intro i
  simp only [phase, count_shift ht]
  exact propext (by omega)

open scoped Classical

theorem phase_step (b : Bool) (i : ℕ) :
    (phase t b (i + 1) ↔ if t i then ¬ phase t b i else phase t b i) := by
  by_cases h : t i <;> simp [phase, count_succ, h]
  omega

theorem perfect_iff :
    (∀ i, ¬ Broken Nat.succ t w i) ↔ ∃! b, survives Nat.succ t w = phase t b := by
  classical
  have edge (i : ℕ) :
      ¬ Broken Nat.succ t w i ↔
        (survives Nat.succ t w (i + 1) ↔
          if t i then ¬ survives Nat.succ t w i else survives Nat.succ t w i) := by
    unfold Broken survives
    split <;> tauto
  constructor
  · intro h
    let b := decide (survives Nat.succ t w 0)
    have init : survives Nat.succ t w 0 ↔ b = true := by simp [b]
    refine ⟨b, ?_, ?_⟩
    · funext i
      apply propext
      induction i with
      | zero => rw [init]; cases b <;> simp [phase]
      | succ i ih => rw [(edge i).mp (h i), phase_step, ih]
    · intro c hc
      rw [hc] at init
      cases c <;> simp [phase] at init <;> exact init.symm
  · rintro ⟨b, hb, _⟩ i
    rw [edge, hb]
    exact phase_step b i

/-- Distance from i to the next twist strictly after i, including that twist.
Only used on periodic words with a nonempty twist set. -/
noncomputable def gap (t : ℕ → Prop) (i : ℕ) :=
  sInf {d | Near Nat.succ t d (i + 1)}

theorem gap_le (ht : Repeats t k) (pos : 0 < count t k) (i D : ℕ) :
    gap t i ≤ D ↔ Near Nat.succ t D (i + 1) := by
  have ex : {d | Near Nat.succ t d (i + 1)}.Nonempty := ⟨k, lap_near ht pos _⟩
  exact ⟨near_mono _ _ (Nat.sInf_mem ex), fun h => Nat.sInf_le h⟩

/-- Largest forward gap on twists kept by this phase. -/
noncomputable def price (t : ℕ → Prop) (k : ℕ) (b : Bool) :=
  ((Finset.range k).filter (kept t (phase t b))).sup (gap t)

theorem phase_allowed (ht : Repeats t k) (pos : 0 < count t k) (even : count t k % 2 = 0)
    (b : Bool) (D : ℕ) :
    Allowed Nat.succ t (phase t b) D ↔ price t k b ≤ D := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  rw [price, Finset.sup_le_iff]
  constructor
  · intro a i hi
    obtain ⟨_, h, s⟩ := Finset.mem_filter.mp hi
    exact (gap_le ht pos i D).mpr (a.budget i h s)
  · intro bound
    refine ⟨fun i h => ?_, fun i h => ?_, fun i _ => ⟨k, lap_near ht pos _⟩, ?_⟩
    · simpa [h] using (phase_step (t := t) b i).symm
    · intro s u
      have e := (phase_step (t := t) b i).mp u
      simp [h, s] at e
    · intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro h s
        by_cases low : i < k
        · exact (gap_le ht pos i D).mp
            (bound i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low, h, s⟩))
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt low)
          rw [ht] at h
          rw [phase_repeats ht even b] at s
          have prev := ih j (by omega) h s
          rw [near_count] at prev ⊢
          rw [← Nat.succ_add, Nat.add_right_comm j.succ k D, count_shift ht, count_shift ht]
          omega

/-- Each phase has an exact threshold, even against irregular fair clocks.
The sufficiency witness itself repeats every k edges and uses only two clocks. -/
theorem phase_price (ht : Repeats t k) (pos : 0 < count t k) (even : count t k % 2 = 0)
    (b : Bool) (D : ℕ) :
    (∃ v, Repeats v k ∧ Fair v ∧ Cap v D ∧ survives Nat.succ t v = phase t b) ↔
      price t k b ≤ D := by
  rw [← phase_allowed ht pos even]
  constructor
  · rintro ⟨v, _, hf, cap, h⟩
    rw [← h]
    exact necessary _ _ v hf cap
  · intro a
    exact ⟨_, schedule_repeats ht (phase_repeats ht even b) D, schedule_fair _ _ _,
      schedule_cap _ _ _, realize_survivors a⟩

theorem perfect_budget (ht : Repeats t k) (pos : 0 < count t k) (even : count t k % 2 = 0)
    (D : ℕ) :
    (∃ v, Repeats v k ∧ Fair v ∧ Cap v D ∧ ∀ i, ¬ Broken Nat.succ t v i) ↔
      min (price t k false) (price t k true) ≤ D := by
  rw [min_le_iff]
  constructor
  · rintro ⟨v, hv, hf, hc, good⟩
    obtain ⟨b, e, _⟩ := perfect_iff.mp good
    have bound := (phase_price ht pos even b D).mp ⟨v, hv, hf, hc, e⟩
    cases b
    · exact Or.inl bound
    · exact Or.inr bound
  · intro h
    obtain ⟨b, hb⟩ : ∃ b, price t k b ≤ D := h.elim (fun x => ⟨false, x⟩) (fun x => ⟨true, x⟩)
    obtain ⟨v, hv, hf, hc, e⟩ := (phase_price ht pos even b D).mpr hb
    refine ⟨v, hv, hf, hc, perfect_iff.mpr ⟨b, e, ?_⟩⟩
    intro c eq
    have init := congrFun (eq.symm.trans e) 0
    cases b <;> cases c <;> simp [phase] at *

end Parallaxis.Repair.Cycle
