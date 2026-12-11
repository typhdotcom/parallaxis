module

public import Parallaxis.Interval

/-!
# Phase 3: Infinite-Clock Schism Beyond Stabilization

In finite propositional multi-clock systems (`MSys`), stabilization forces
**Disjoint Infinite-Clock Consensus** (`MSys.infinite_clock_consensus`): no two
infinite clocks—even completely disjoint ones—can ever render opposite
provability verdicts on any sentence.

Crossing the stabilization wall into two-variable quantified provability logic
shatters consensus completely. On the two-variable quotation language `QFm`
evaluated on natural levels `ℕ` (the `ℕ`-fragment of `Holes.Rank.Two`), the
explicit two-variable sentence

  `parity ↔ ∀η ((□□□η ∧ ¬□□η) → ¬□(¬□η → parity))`

holds at `0` and every odd level, and fails at every positive even level
(`holds_parity_nat`). Consequently, the two disjoint infinite clocks
`evenPosClock` (`{2, 4, 6, ...}`) and `oddClock` (`{1, 3, 5, ...}`) yield
permanently opposite provable verdicts on `parity` without either clock being
finite or inconsistent (`infinite_clock_schism`).
-/

@[expose] public section

namespace Parallaxis.Schism

mutual
/-- Terms of the two-variable quotation language (`0` = self-code, `1` = bound variable). -/
inductive QTm : Type where
  | var : Fin 2 → QTm
  | quote : QFm → QTm
  | sub : Fin 2 → QTm → QTm → QTm
  deriving DecidableEq

/-- Formulas of the two-variable quantified provability language. -/
inductive QFm : Type where
  | fls : QFm
  | imp : QFm → QFm → QFm
  | box : QTm → QFm
  | all : Fin 2 → QFm → QFm
  deriving DecidableEq
end

/-- Term substitution stopping at quotes (`QTm.subst i u t` substitutes `u` for `i` in `t`). -/
def QTm.subst (i : Fin 2) (u : QTm) : QTm → QTm
  | .var j => if j = i then u else .var j
  | .quote φ => .quote φ
  | .sub j t₁ t₂ => .sub j (QTm.subst i u t₁) (QTm.subst i u t₂)

/-- Formula substitution stopping at quotes and respecting `all` binding. -/
def QFm.subst (i : Fin 2) (u : QTm) : QFm → QFm
  | .fls => .fls
  | .imp φ ψ => .imp (QFm.subst i u φ) (QFm.subst i u ψ)
  | .box t => .box (QTm.subst i u t)
  | .all j φ => if j = i then .all j φ else .all j (QFm.subst i u φ)

/-- Evaluate quotation-and-substitution terms to formulas. -/
def QTm.eval : QTm → QFm
  | .var _ => .fls
  | .quote φ => φ
  | .sub i t u => QFm.subst i (.quote u.eval) t.eval

/-- Formula connective depth (invariant under term substitution). -/
def QFm.depth : QFm → ℕ
  | .fls => 0
  | .box _ => 0
  | .imp φ ψ => φ.depth + ψ.depth + 1
  | .all _ φ => φ.depth + 1

theorem QFm.depth_subst (i : Fin 2) (u : QTm) : ∀ φ : QFm, (QFm.subst i u φ).depth = φ.depth
  | .fls => rfl
  | .box _ => rfl
  | .imp φ ψ => by simp [QFm.subst, QFm.depth, depth_subst i u φ, depth_subst i u ψ]
  | .all j φ => by
    unfold QFm.subst
    split_ifs
    · rfl
    · simp [QFm.depth, depth_subst i u φ]

/-- Auxiliary evaluator at a fixed level `n`, given truth at all strictly earlier levels. -/
def HoldsAt (n : ℕ) (prev : ∀ m < n, QFm → Prop) (φ : QFm) : Prop :=
  match φ with
  | .fls => False
  | .imp φ₁ φ₂ => HoldsAt n prev φ₁ → HoldsAt n prev φ₂
  | .box t => ∀ m (hm : m < n), prev m hm t.eval
  | .all i ψ => ∀ η : QFm, HoldsAt n prev (QFm.subst i (.quote η) ψ)
termination_by φ.depth
decreasing_by
  all_goals simp [QFm.depth, QFm.depth_subst]

/-- Natural-level GL truth semantics for `QFm`. -/
def Holds (n : ℕ) (φ : QFm) : Prop :=
  HoldsAt n (fun m _ => Holds m) φ
termination_by n

theorem holds_fls (n : ℕ) : Holds n .fls ↔ False := by
  rw [Holds, HoldsAt]

theorem holds_imp (n : ℕ) (φ ψ : QFm) :
    Holds n (.imp φ ψ) ↔ (Holds n φ → Holds n ψ) := by
  rw [Holds, HoldsAt, ← Holds, ← Holds]

theorem holds_box (n : ℕ) (t : QTm) :
    Holds n (.box t) ↔ ∀ m < n, Holds m t.eval := by
  rw [Holds, HoldsAt]

theorem holds_all (n : ℕ) (i : Fin 2) (φ : QFm) :
    Holds n (.all i φ) ↔ ∀ η : QFm, Holds n (QFm.subst i (.quote η) φ) := by
  rw [Holds, HoldsAt]
  exact forall_congr' fun η => by rw [← Holds]

/-- `Alive φ n` means `□⌜φ⌝` holds at level `n`, i.e., `φ` holds at all `m < n`. -/
def Alive (φ : QFm) (n : ℕ) : Prop :=
  ∀ m < n, Holds m φ

/-- `FirstFails φ k` means `k` is the exact first natural level where `φ` fails. -/
def FirstFails (φ : QFm) (k : ℕ) : Prop :=
  (∀ m < k, Holds m φ) ∧ ¬ Holds k φ

theorem FirstFails.alive_iff {φ : QFm} {k : ℕ} (h : FirstFails φ k) (n : ℕ) :
    Alive φ n ↔ n ≤ k := by
  unfold Alive
  constructor
  · intro hal
    by_contra hlt
    exact h.2 (hal k (by omega))
  · intro hle m hm
    exact h.1 m (lt_of_lt_of_le hm hle)

theorem FirstFails.box {φ : QFm} {k : ℕ} (h : FirstFails φ k) :
    FirstFails (.box (.quote φ)) (k + 1) := by
  refine ⟨fun m hm => ?_, fun hb => ?_⟩
  · rw [holds_box]; exact (h.alive_iff m).mpr (Nat.le_of_lt_succ hm)
  · rw [holds_box] at hb
    exact h.2 (hb k (Nat.lt_succ_self k))

theorem exists_firstFails_of_not {φ : QFm} {n : ℕ} (h : ¬ Holds n φ) :
    ∃ k, FirstFails φ k := by
  classical
  have hex : ∃ m, ¬ Holds m φ := ⟨n, h⟩
  refine ⟨Nat.find hex, fun m hm => ?_, Nat.find_spec hex⟩
  by_contra hnf
  exact Nat.find_min hex hm hnf

/-- `iterBoxBot k = □^k ⊥`, which first fails at level `k`. -/
def iterBoxBot : ℕ → QFm
  | 0 => .fls
  | k + 1 => .box (.quote (iterBoxBot k))

theorem firstFails_iterBoxBot : ∀ k : ℕ, FirstFails (iterBoxBot k) k
  | 0 => ⟨fun _ hm => absurd hm (Nat.not_lt_zero _), fun h => (holds_fls 0).mp h⟩
  | k + 1 => (firstFails_iterBoxBot k).box

/-! ### The two-variable non-stabilizing sentence `parity` -/

/-- Term for `□u` using bound variable `1`. -/
def bx (u : QTm) : QTm :=
  .sub 1 (.quote (.box (.var 1))) u

theorem eval_bx (u : QTm) : (bx u).eval = .box (.quote u.eval) := by
  simp [bx, QTm.eval, QFm.subst, QTm.subst]

/-- Term for `¬□η → parity` built from self-code `B` at slot `0`. -/
def selfT (B η : QTm) : QTm :=
  .sub 0 (.sub 1 B η) B

/-- `∀η (□□□η → (□(self) → □□η))` with self-code at `0` and bound `η` at `1`. -/
def body : QFm :=
  .all 1 (.imp (.box (bx (bx (.var 1))))
    (.imp (.box (selfT (.var 0) (.var 1))) (.box (bx (.var 1)))))

/-- Self-code template `¬□η → body`. -/
def tmpl : QFm :=
  .imp (.imp (.box (.var 1)) .fls) body

/-- The two-variable parity sentence `parity` in `QFm`. -/
def parity : QFm :=
  QFm.subst 0 (.quote tmpl) body

theorem eval_selfT (η : QFm) :
    (selfT (.quote tmpl) (.quote η)).eval =
      .imp (.imp (.box (.quote η)) .fls) parity := by
  simp [selfT, QTm.eval, tmpl, parity, body, QFm.subst, QTm.subst]

theorem holds_parity (n : ℕ) :
    Holds n parity ↔ ∀ η : QFm,
      (Alive (.box (.quote (.box (.quote η)))) n ∧ ¬ Alive (.box (.quote η)) n) →
        ¬ ∀ m < n, ¬ Alive η m → Holds m parity := by
  have hs : QFm.subst 0 (.quote tmpl) body =
      QFm.all 1 (QFm.imp (.box (bx (bx (.var 1))))
        (QFm.imp (.box (selfT (.quote tmpl) (.var 1))) (.box (bx (.var 1))))) := by
    simp [body, bx, selfT, QFm.subst, QTm.subst]
  have key : Holds n parity ↔ ∀ η : QFm, Holds n
      (QFm.subst 1 (.quote η)
        (QFm.imp (.box (bx (bx (.var 1))))
          (QFm.imp (.box (selfT (.quote tmpl) (.var 1))) (.box (bx (.var 1)))))) := by
    rw [parity, hs, holds_all]
  refine key.trans (forall_congr' fun η => ?_)
  have he : QFm.subst 1 (.quote η)
      (QFm.imp (.box (bx (bx (.var 1))))
        (QFm.imp (.box (selfT (.quote tmpl) (.var 1))) (.box (bx (.var 1))))) =
      QFm.imp (.box (bx (bx (.quote η))))
        (QFm.imp (.box (selfT (.quote tmpl) (.quote η))) (.box (bx (.quote η)))) := by
    simp [bx, selfT, QFm.subst, QTm.subst]
  rw [he, holds_imp, holds_imp, holds_box, holds_box, holds_box, eval_selfT]
  simp only [eval_bx, QTm.eval, holds_imp, holds_box, holds_fls, Alive]
  tauto

theorem premise_iff {η : QFm} {k : ℕ} (h : FirstFails η k) (n : ℕ) :
    (Alive (.box (.quote (.box (.quote η)))) n ∧ ¬ Alive (.box (.quote η)) n) ↔
      n = k + 2 := by
  rw [h.box.box.alive_iff, h.box.alive_iff]
  omega

theorem premise_fails {η : QFm} {n : ℕ}
    (h : Alive (.box (.quote (.box (.quote η)))) n ∧ ¬ Alive (.box (.quote η)) n) :
    ∃ k, FirstFails η k ∧ n = k + 2 := by
  have h2 := h.2
  unfold Alive at h2
  push Not at h2
  obtain ⟨m, -, hm⟩ := h2
  rw [holds_box] at hm
  push Not at hm
  obtain ⟨j, -, hj⟩ := hm
  obtain ⟨k, hk⟩ := exists_firstFails_of_not hj
  exact ⟨k, hk, (premise_iff hk n).mp h⟩

theorem holds_parity_zero : Holds 0 parity := by
  rw [holds_parity]
  intro η hη
  obtain ⟨k, -, heq⟩ := premise_fails hη
  omega

theorem holds_parity_one : Holds 1 parity := by
  rw [holds_parity]
  intro η hη
  obtain ⟨k, -, heq⟩ := premise_fails hη
  omega

theorem holds_parity_add_two (k : ℕ) :
    Holds (k + 2) parity ↔ ¬ Holds (k + 1) parity := by
  rw [holds_parity]
  constructor
  · intro hP hPrev
    have hk := firstFails_iterBoxBot k
    refine hP (iterBoxBot k) ((premise_iff hk (k + 2)).mpr rfl) fun m hm hna => ?_
    have hgt : k < m := by
      by_contra hle
      exact hna ((hk.alive_iff m).mpr (by omega))
    have heq : m = k + 1 := by omega
    rw [heq]
    exact hPrev
  · intro hNotPrev η hη hall
    obtain ⟨k', hk', heq⟩ := premise_fails hη
    have hk_eq : k' = k := by omega
    subst k'
    have hna : ¬ Alive η (k + 1) := by
      rw [hk'.alive_iff]; omega
    exact hNotPrev (hall (k + 1) (by omega) hna)

/-- **Non-stabilizing oscillation on `ℕ`.** `parity` holds at `0` and all odd
levels, and fails at all positive even levels. -/
theorem holds_parity_nat (n : ℕ) : Holds n parity ↔ n = 0 ∨ n % 2 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [holds_parity_zero]
  | one =>
    simp [holds_parity_one]
  | more k _ ih1 =>
    rw [holds_parity_add_two, ih1]
    omega

/-! ### Phase 3: Infinite-Clock Schism -/

/-- Infinite clock ticking on positive even levels `{2, 4, 6, ...}`. -/
def evenPosClock : Clock :=
  fun m => decide (0 < m ∧ m % 2 = 0)

/-- Infinite clock ticking on odd levels `{1, 3, 5, ...}`. -/
def oddClock : Clock :=
  fun m => decide (m % 2 = 1)

theorem isInfinite_evenPosClock : MSys.IsInfinite evenPosClock := by
  intro N
  refine ⟨2 * (N + 1), by omega, ?_⟩
  simp [evenPosClock]

theorem isInfinite_oddClock : MSys.IsInfinite oddClock := by
  intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  simp [oddClock]

theorem disjoint_evenPos_odd :
    ∀ m, ¬ (evenPosClock m = true ∧ oddClock m = true) := by
  intro m ⟨h0, h1⟩
  simp only [evenPosClock, oddClock, decide_eq_true_eq] at h0 h1
  omega

/-- **Phase 3: Infinite-Clock Schism.**
Once self-reference crosses the stabilization wall into two-variable quantified
provability logic (`parity`), `MSys.infinite_clock_consensus` shatters: two
disjoint infinite clocks (`evenPosClock` and `oddClock`) permanently render
opposite provable verdicts on the exact same sentence `parity` without either
clock being finite or inconsistent. -/
theorem infinite_clock_schism :
    MSys.IsInfinite evenPosClock ∧
    MSys.IsInfinite oddClock ∧
    (∀ m, ¬ (evenPosClock m = true ∧ oddClock m = true)) ∧
    (∀ m, oddClock m = true → Holds m parity) ∧
    (∀ m, evenPosClock m = true → ¬ Holds m parity) := by
  refine ⟨isInfinite_evenPosClock, isInfinite_oddClock, disjoint_evenPos_odd, ?_, ?_⟩
  · intro m hm
    simp only [oddClock, decide_eq_true_eq] at hm
    exact (holds_parity_nat m).mpr (Or.inr hm)
  · intro m hm hp
    simp only [evenPosClock, decide_eq_true_eq] at hm
    have h := (holds_parity_nat m).mp hp
    omega

end Parallaxis.Schism
