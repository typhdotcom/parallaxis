module

public import Parallaxis.Completion
public import Parallaxis.Heyting

/-!
# Endogenous Mutual Clocking, Logical Reciprocity, Catalytic Immunity, and Currency Transduction

This module drops the premise that provability clocks `W : C → ℕ → Bool` are
free exogenous inputs handed down from outside the universe, and flips
`parallaxis_tfae` from clock-side separation to system-side immunity:

1. **Closed-Universe Mutual Rigidity & Starvation (`mutual_rigidity_dichotomy`,
   `mutual_starvation_witness`)**:
   Two single-clock systems `(A, outA)` and `(B, outB)` clock each other
   endogenously (`A` ticks at levels where `B`'s vertex `outB` holds; `B` ticks
   at levels where `A`'s vertex `outA` holds). Because level `n` only queries
   levels `< n`, the coupled dynamics is structurally recursive and well-founded
   on `ℕ`, and satisfies `mutualValA n v = A.val1 clockFromB n v`. Consequently:
   - both sides still obey the 2-flip Interval Law and stabilize (no perpetual
     oscillation in a closed finite box-monotone universe);
   - `clockFromB` is infinite iff `B`'s mutual limit at `outB` is `true`, in
     which case `A` is **100% rigid** (same limit and holes as on `fullClock`);
   - otherwise `clockFromB` is bounded and `A` freezes permanently at snapshot
     `A.valBase (ticks clockFromB N)`.
   Thus closing a 1-clock universe can alter limits **only by killing time
   itself**: two solo-`true` Gödel sentences (`x ↔ ¬□x`) succeed under one-way
   clocking (`limit = true` on both sides), yet under mutual clocking deadlock
   at frame `0` into permanent `false` with zero ticks (**Mutual Starvation**).

2. **Logical Reciprocity (`logical_reciprocity`)**:
   When each bimodal subsystem keeps its own baseline clock (`fullClock` on
   clock `false`) and observes the partner's clock vertex on clock `true`, the
   3-vertex connected system `recipSys` (`out = 0`, its own Gödel sentence)
   exhibits the following directed coupling effects:
   - **one-way clocking `A → B`** leaves the source `A` on its synchronized baseline
     (unchanged trace, `limit 1 = true`, `¬ IsHole 2`) while igniting the
     recipient `B` (`limit 1 = false`, vertex `2` becomes a hole for both
     `fullClock` and `A`'s clock);
   - **mutual clocking** produces these changes on **both** `A` and `B`
     simultaneously (both flip `limit 1 : true → false` and ignite vertex `2`
     into a hole).
   In this witness, each output clock is autonomous: it equals `skipClock {0}`
   regardless of the partner's clock, so both directed effects use that same clock.

3. **Universal-Catalyst Theorem for Vacuum Immunity (`vacuumImmune_tfae`,
   `immuneVacuumSys_nontrivial_immune`)**:
   Flipping `parallaxis_tfae`'s quantifiers for a bimodal `MSys`: the following
   four conditions are equivalent (`List.TFAE`):
   - universal immunity (`stabM (pairClock W₀ W₁) = 0`) against *all* clock
     pairs `W₀, W₁ : Clock` (infinite or finite);
   - immunity against all *infinite* clock pairs;
   - immunity on just the three minimal `Con(T)` probes
     `(fullClock, fullClock)`, `(fullClock, skipClock {0})`, and
     `(skipClock {0}, fullClock)`;
   - a decidable frame-0 edge-survival criterion (`frame0BoxesAfter`).
   In particular, `Con(T)` is a **universal vacuum catalyst**: if a bimodal
   vacuum survives `Con(T)` from both sides, no clock pair in Cantor space can
   ignite it. `immuneVacuumSys` witnesses a nontrivial two-clock immune vacuum
   with dying edges on both clocks.

4. **Sawtooth Currency Transduction (`seed_bit_conservation`,
   `flat_goedel_bias_dominates`, `sawtooth_currency_transduction`)**:
   For the empirical-frequency lower bound `seedBias p + binEntropy p ≥ Real.log 2`:
   - on **every** flat Heyting–GL frame and every `acc`-chain of length `N + 1`,
     the Gödel sentence `goedelMSys` (`x₀ ↔ ¬□_i x₀`) recovers classical
     negation (`g ↔ ¬□_i g`) at every world of the chain, is `False` at **at
     most 1** world of the chain, and for `N ≥ 1` has
     `bias (freq g) ≥ ((N - 1) / (N + 1)) * Real.log 2` (approaching 100%
     bias / 0% entropy);
   - on the ruler-locked `sawtoothFrame (2 * m + 1)` (zero 1D ruler lag),
     `freq g = 1 / 2` identically, driving **`bias = 0`** and
     **`binEntropy = Real.log 2`** (maximal binary marginal entropy, exact floor).
   These quantities describe the truth value at a uniformly sampled chain
   position and depend only on frequency, so temporal reordering preserves them.
-/

@[expose] public section

namespace Parallaxis

open MSys

/-! ### Section 1: Closed-Universe Mutual Clocking (Rigidity vs. Starvation) -/

/-- Joint structurally-recursive edge-survival state of two single-clock
systems `(A, outA)` and `(B, outB)` clocking each other endogenously. -/
def mutualBoxes {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    ℕ → (EA → Bool) × (EB → Bool)
  | 0 => (fun _ => true, fun _ => true)
  | n + 1 =>
    let p := mutualBoxes A outA B outB n
    let vA := A.evalAt p.1
    let vB := B.evalAt p.2
    (fun e => p.1 e && (!vB outB || (vA (A.tgt e) ^^ A.b e)),
     fun e => p.2 e && (!vA outA || (vB (B.tgt e) ^^ B.b e)))

/-- Truth value of vertex `v` of `A` at level `n` in the mutually clocked pair `(A, B)`. -/
def mutualValA {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VA) : Bool :=
  A.evalAt (mutualBoxes A outA B outB n).1 v

/-- Truth value of vertex `v` of `B` at level `n` in the mutually clocked pair `(A, B)`. -/
def mutualValB {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VB) : Bool :=
  B.evalAt (mutualBoxes A outA B outB n).2 v

/-- The endogenous clock delivered by `B`'s output vertex `outB` to `A`. -/
def clockFromB {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) : Clock :=
  fun n => mutualValB A outA B outB n outB

/-- The endogenous clock delivered by `A`'s output vertex `outA` to `B`. -/
def clockFromA {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) : Clock :=
  fun n => mutualValA A outA B outB n outA

theorem mutualBoxes_eq_boxesAt {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    ∀ n : ℕ,
      (mutualBoxes A outA B outB n).1 = A.boxesAt (constClock (clockFromB A outA B outB)) n ∧
      (mutualBoxes A outA B outB n).2 = B.boxesAt (constClock (clockFromA A outA B outB)) n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ihA, ihB⟩ := mutualBoxes_eq_boxesAt A outA B outB n
    constructor
    · funext e
      change ((mutualBoxes A outA B outB n).1 e &&
          (!mutualValB A outA B outB n outB ||
            (A.evalAt (mutualBoxes A outA B outB n).1 (A.tgt e) ^^ A.b e))) =
        (A.boxesAt (constClock (clockFromB A outA B outB)) n e &&
          (!constClock (clockFromB A outA B outB) (A.clk e) n ||
            (A.evalAt (A.boxesAt (constClock (clockFromB A outA B outB)) n) (A.tgt e) ^^ A.b e)))
      rw [ihA]
      rfl
    · funext e
      change ((mutualBoxes A outA B outB n).2 e &&
          (!mutualValA A outA B outB n outA ||
            (B.evalAt (mutualBoxes A outA B outB n).2 (B.tgt e) ^^ B.b e))) =
        (B.boxesAt (constClock (clockFromA A outA B outB)) n e &&
          (!constClock (clockFromA A outA B outB) (B.clk e) n ||
            (B.evalAt (B.boxesAt (constClock (clockFromA A outA B outB)) n) (B.tgt e) ^^ B.b e)))
      rw [ihB]
      rfl

theorem mutualValA_eq_val1 {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VA) :
    mutualValA A outA B outB n v = A.val1 (clockFromB A outA B outB) n v := by
  unfold mutualValA MSys.val1 MSys.val
  rw [(mutualBoxes_eq_boxesAt A outA B outB n).1]

theorem mutualValB_eq_val1 {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB)
    (n : ℕ) (v : VB) :
    mutualValB A outA B outB n v = B.val1 (clockFromA A outA B outB) n v := by
  unfold mutualValB MSys.val1 MSys.val
  rw [(mutualBoxes_eq_boxesAt A outA B outB n).2]

/-- **Closed-Universe Mutual Time-Warp.** Even under mutual endogenous clocking,
each subsystem tracks its base trace evaluated at the partner's tick count. -/
theorem mutual_timeWarp {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    (∀ v : VA, mutualValA A outA B outB n v = A.valBase (ticks (clockFromB A outA B outB) n) v) ∧
    (∀ v : VB, mutualValB A outA B outB n v = B.valBase (ticks (clockFromA A outA B outB) n) v) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [mutualValA_eq_val1, A.val_timeWarp]
  · rw [mutualValB_eq_val1, B.val_timeWarp]

/-- **Closed-Universe Interval Law.** Mutual endogenous clocking of two finite
1-clock `MSys` still obeys the exact 2-flip Interval Law on every vertex of
both subsystems, forbidding perpetual oscillation. -/
theorem mutual_interval_law {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    (∀ v : VA, ∀ N : ℕ,
      ((Finset.range N).filter fun n =>
        mutualValA A outA B outB (n + 1) v ≠ mutualValA A outA B outB n v).card ≤ 2) ∧
    (∀ v : VB, ∀ N : ℕ,
      ((Finset.range N).filter fun n =>
        mutualValB A outA B outB (n + 1) v ≠ mutualValB A outA B outB n v).card ≤ 2) := by
  constructor
  · intro v N
    have heq : ((Finset.range N).filter fun n =>
        mutualValA A outA B outB (n + 1) v ≠ mutualValA A outA B outB n v) =
      (Finset.range N).filter fun n =>
        A.val (constClock (clockFromB A outA B outB)) (n + 1) v ≠
          A.val (constClock (clockFromB A outA B outB)) n v := by
      ext n
      simp only [Finset.mem_filter, mutualValA_eq_val1, MSys.val1]
    rw [heq]
    exact A.card_changes_le_two (constClock (clockFromB A outA B outB)) v N
  · intro v N
    have heq : ((Finset.range N).filter fun n =>
        mutualValB A outA B outB (n + 1) v ≠ mutualValB A outA B outB n v) =
      (Finset.range N).filter fun n =>
        B.val (constClock (clockFromA A outA B outB)) (n + 1) v ≠
          B.val (constClock (clockFromA A outA B outB)) n v := by
      ext n
      simp only [Finset.mem_filter, mutualValB_eq_val1, MSys.val1]
    rw [heq]
    exact B.card_changes_le_two (constClock (clockFromA A outA B outB)) v N

/-- **Closed-Universe Mutual Rigidity & Starvation Dichotomy.**
In a mutually clocked 1-clock universe `(A, B)`, `B`'s endogenous clock
`clockFromB` stabilizes to `B`'s mutual limit at `outB`:
- if that limit is `true`, `clockFromB` is infinite and `A` is **100% rigid**
  (identical limit and identical holes to `A` on `fullClock`);
- if that limit is `false`, `clockFromB` is bounded (finite time) and `A`
  freezes permanently at snapshot `A.valBase (ticks clockFromB N)`. -/
theorem mutual_rigidity_dichotomy {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    (B.limit (constClock (clockFromA A outA B outB)) outB = true →
      IsInfinite (clockFromB A outA B outB) ∧
      (∀ v : VA, A.limit (constClock (clockFromB A outA B outB)) v =
        A.limit (constClock fullClock) v) ∧
      (∀ v : VA, A.IsHole (constClock (clockFromB A outA B outB)) (clockFromB A outA B outB) v ↔
        A.IsHole (constClock fullClock) fullClock v)) ∧
    (B.limit (constClock (clockFromA A outA B outB)) outB = false →
      ∃ N : ℕ, (∀ m ≥ N, clockFromB A outA B outB m = false) ∧
        ∀ n ≥ N, ∀ v : VA,
          mutualValA A outA B outB n v = A.valBase (ticks (clockFromB A outA B outB) N) v) := by
  let WA := clockFromA A outA B outB
  let WB := clockFromB A outA B outB
  obtain ⟨N₀, hN₀⟩ := B.eventually_eq_limit_vertex (constClock WA) outB
  have hWB_eq : ∀ m ≥ N₀, WB m = B.limit (constClock WA) outB := by
    intro m hm
    change mutualValB A outA B outB m outB = B.limit (constClock WA) outB
    rw [mutualValB_eq_val1]
    exact hN₀ m hm
  constructor
  · intro htrue
    have hinf : IsInfinite WB := by
      intro k
      refine ⟨max k N₀, le_max_left _ _, ?_⟩
      rw [hWB_eq (max k N₀) (le_max_right _ _), htrue]
    refine ⟨hinf, fun v => A.limit_eq_of_isInfinite hinf v,
      fun v => A.isHole_iff_of_isInfinite hinf v⟩
  · intro hfalse
    have hbd : ∀ m ≥ N₀, WB m = false := fun m hm => by rw [hWB_eq m hm, hfalse]
    refine ⟨N₀, hbd, fun n hn v => ?_⟩
    rw [mutualValA_eq_val1]
    exact A.val1_freeze_of_bounded hbd hn v

/-- The 1-vertex, 1-edge single-clock Gödel sentence `x ↔ ¬□x`. -/
def goedel1Sys : MSys Unit Unit Unit where
  src _ := ()
  tgt _ := ()
  clk _ := ()
  a _ := true
  b _ := false
  ν _ := false

private theorem goedel1_valBase_zero : goedel1Sys.valBase 0 () = false := by decide

private theorem goedel1_valBase_succ (n : ℕ) : goedel1Sys.valBase (n + 1) () = true := by
  have h1 : ∀ e : Unit, ¬ goedel1Sys.boxAt (constClock fullClock) e 1 ∨
      goedel1Sys.lit (constClock fullClock) e 1 := by decide
  have heq := MSys.val_eq_of_ge_cert goedel1Sys (constClock fullClock) h1 (Nat.succ_le_succ (Nat.zero_le n)) ()
  change goedel1Sys.valBase (n + 1) () = goedel1Sys.valBase 1 () at heq
  rw [heq]
  decide

/-- **Mutual Starvation Witness.**
Two copies of the solo-`true` Gödel sentence `goedel1Sys`:
1. solo on `fullClock`, `limit = true`;
2. under one-way endogenous clocking (`A` on `fullClock`, `B` on `A`'s trace),
   `A`'s trace is an infinite clock and `B` still achieves `limit = true`;
3. under mutual endogenous clocking (`A` and `B` clock each other), neither
   clock ever ticks (`ticks = 0`), and **both** limits flip from `true` to
   `false` permanently. -/
theorem mutual_starvation_witness :
    goedel1Sys.limit (constClock fullClock) () = true ∧
    IsInfinite (fun n => goedel1Sys.valBase n ()) ∧
    goedel1Sys.limit (constClock (fun n => goedel1Sys.valBase n ())) () = true ∧
    (∀ n, mutualValA goedel1Sys () goedel1Sys () n () = false ∧
          mutualValB goedel1Sys () goedel1Sys () n () = false) ∧
    goedel1Sys.limit (constClock (clockFromB goedel1Sys () goedel1Sys ())) () = false ∧
    goedel1Sys.limit (constClock (clockFromA goedel1Sys () goedel1Sys ())) () = false := by
  have h1 : ∀ e : Unit, ¬ goedel1Sys.boxAt (constClock fullClock) e 1 ∨
      goedel1Sys.lit (constClock fullClock) e 1 := by decide
  have hbase_lim : goedel1Sys.limit (constClock fullClock) () = true := by
    rw [MSys.limit_eq_of_cert _ _ h1]
    decide
  have honeway_inf : IsInfinite (fun n => goedel1Sys.valBase n ()) := fun k =>
    ⟨k + 1, Nat.le_succ k, goedel1_valBase_succ k⟩
  have honeway_lim : goedel1Sys.limit (constClock (fun n => goedel1Sys.valBase n ())) () = true := by
    rw [goedel1Sys.limit_eq_of_isInfinite honeway_inf, hbase_lim]
  have hboxes_const : ∀ n, mutualBoxes goedel1Sys () goedel1Sys () n = (fun _ => true, fun _ => true) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [mutualBoxes, ih]
      have h0 : goedel1Sys.evalAt (fun _ => true) () = false := by decide
      ext e <;> simp [h0]
  have hval_false : ∀ n, mutualValA goedel1Sys () goedel1Sys () n () = false ∧
      mutualValB goedel1Sys () goedel1Sys () n () = false := by
    intro n
    unfold mutualValA mutualValB
    rw [hboxes_const n]
    exact ⟨by decide, by decide⟩
  have hlimA : goedel1Sys.limit (constClock (clockFromB goedel1Sys () goedel1Sys ())) () = false := by
    obtain ⟨N, hN⟩ := goedel1Sys.eventually_eq_limit_vertex
      (constClock (clockFromB goedel1Sys () goedel1Sys ())) ()
    rw [← hN N le_rfl]
    change goedel1Sys.val1 (clockFromB goedel1Sys () goedel1Sys ()) N () = false
    rw [← mutualValA_eq_val1]
    exact (hval_false N).1
  have hlimB : goedel1Sys.limit (constClock (clockFromA goedel1Sys () goedel1Sys ())) () = false := by
    obtain ⟨N, hN⟩ := goedel1Sys.eventually_eq_limit_vertex
      (constClock (clockFromA goedel1Sys () goedel1Sys ())) ()
    rw [← hN N le_rfl]
    change goedel1Sys.val1 (clockFromA goedel1Sys () goedel1Sys ()) N () = false
    rw [← mutualValB_eq_val1]
    exact (hval_false N).2
  exact ⟨hbase_lim, honeway_inf, honeway_lim, hval_false, hlimA, hlimB⟩

/-! ### Section 2: Logical Reciprocity (Coupled 2-Clock Observers) -/

/-- Joint structurally-recursive edge-survival state of two bimodal systems
`(A, outA)` and `(B, outB)` where each retains `fullClock` on clock `false`
and observes the partner's clock vertex on clock `true`. -/
def coupledBoxes {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB) :
    ℕ → (EA → Bool) × (EB → Bool)
  | 0 => (fun _ => true, fun _ => true)
  | n + 1 =>
    let p := coupledBoxes A outA B outB n
    let vA := A.evalAt p.1
    let vB := B.evalAt p.2
    (fun e => p.1 e && (!(if A.clk e then vB outB else true) || (vA (A.tgt e) ^^ A.b e)),
     fun e => p.2 e && (!(if B.clk e then vA outA else true) || (vB (B.tgt e) ^^ B.b e)))

/-- Truth value of vertex `v` of `A` at level `n` under mutual 2-clock coupling. -/
def coupledValA {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB)
    (n : ℕ) (v : VA) : Bool :=
  A.evalAt (coupledBoxes A outA B outB n).1 v

/-- Truth value of vertex `v` of `B` at level `n` under mutual 2-clock coupling. -/
def coupledValB {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB)
    (n : ℕ) (v : VB) : Bool :=
  B.evalAt (coupledBoxes A outA B outB n).2 v

/-- Clock delivered by `B` to `A`'s clock-`true` edges under mutual 2-clock coupling. -/
def coupledClockFromB {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB) : Clock :=
  fun n => coupledValB A outA B outB n outB

/-- Clock delivered by `A` to `B`'s clock-`true` edges under mutual 2-clock coupling. -/
def coupledClockFromA {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB) : Clock :=
  fun n => coupledValA A outA B outB n outA

theorem coupledBoxes_eq_boxesAt {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB) :
    ∀ n : ℕ,
      (coupledBoxes A outA B outB n).1 =
        A.boxesAt (pairClock fullClock (coupledClockFromB A outA B outB)) n ∧
      (coupledBoxes A outA B outB n).2 =
        B.boxesAt (pairClock fullClock (coupledClockFromA A outA B outB)) n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ihA, ihB⟩ := coupledBoxes_eq_boxesAt A outA B outB n
    constructor
    · funext e
      change ((coupledBoxes A outA B outB n).1 e &&
          (!(if A.clk e then coupledValB A outA B outB n outB else true) ||
            (A.evalAt (coupledBoxes A outA B outB n).1 (A.tgt e) ^^ A.b e))) =
        (A.boxesAt (pairClock fullClock (coupledClockFromB A outA B outB)) n e &&
          (!pairClock fullClock (coupledClockFromB A outA B outB) (A.clk e) n ||
            (A.evalAt (A.boxesAt (pairClock fullClock (coupledClockFromB A outA B outB)) n)
              (A.tgt e) ^^ A.b e)))
      rw [ihA]
      cases A.clk e <;> rfl
    · funext e
      change ((coupledBoxes A outA B outB n).2 e &&
          (!(if B.clk e then coupledValA A outA B outB n outA else true) ||
            (B.evalAt (coupledBoxes A outA B outB n).2 (B.tgt e) ^^ B.b e))) =
        (B.boxesAt (pairClock fullClock (coupledClockFromA A outA B outB)) n e &&
          (!pairClock fullClock (coupledClockFromA A outA B outB) (B.clk e) n ||
            (B.evalAt (B.boxesAt (pairClock fullClock (coupledClockFromA A outA B outB)) n)
              (B.tgt e) ^^ B.b e)))
      rw [ihB]
      cases B.clk e <;> rfl

theorem coupledValA_eq_val {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB)
    (n : ℕ) (v : VA) :
    coupledValA A outA B outB n v =
      A.val (pairClock fullClock (coupledClockFromB A outA B outB)) n v := by
  unfold coupledValA MSys.val
  rw [(coupledBoxes_eq_boxesAt A outA B outB n).1]

theorem coupledValB_eq_val {VA EA VB EB : Type*} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Bool) (outA : VA) (B : MSys VB EB Bool) (outB : VB)
    (n : ℕ) (v : VB) :
    coupledValB A outA B outB n v =
      B.val (pairClock fullClock (coupledClockFromA A outA B outB)) n v := by
  unfold coupledValB MSys.val
  rw [(coupledBoxes_eq_boxesAt A outA B outB n).2]

/-- Connected 3-vertex, 4-edge Reciprocity system (`out = 0`):
- `x0 ↔ ¬□₀ x0` (own Gödel clock vertex: `false, true, true, ...`)
- `x1 ↔ ¬(¬□₀ x0 ∧ □₁ x0)` (phase detector comparing own vs. partner clock)
- `x2 ↔ ¬□₀ x1` (hole witness ignited by phase interference) -/
def recipSys : MSys (Fin 3) (Fin 4) Bool :=
  mkMSys
    [ (0, 0, true,  false, false),
      (1, 0, true,  false, false),
      (1, 0, false, false, true),
      (2, 1, true,  false, false) ]
    (fun | 0 => false | 1 => true | 2 => false)

private theorem recipSys_val0_any (W : Clock) :
    ∀ n : ℕ, recipSys.val (pairClock fullClock W) n 0 = skipClock {0} n := by
  have hbox0 : ∀ n : ℕ, recipSys.boxesAt (pairClock fullClock W) n 0 = decide (n = 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero =>
        change (true && (!fullClock 0 || (recipSys.evalAt (fun _ => true) 0 ^^ false))) = false
        decide
      | succ m' =>
        change (recipSys.boxesAt (pairClock fullClock W) (m' + 1) 0 && _) = false
        rw [ih]
        rfl
  intro n
  rw [MSys.val, MSys.evalAt]
  have hν : recipSys.ν 0 = false := rfl
  rw [hν, Bool.false_xor, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  have hskip : skipClock {0} n = true ↔ n ≠ 0 := by cases n <;> simp [skipClock]
  rw [hskip]
  constructor
  · intro hall
    have h0 := hall 0 rfl
    change (true ^^ recipSys.boxesAt (pairClock fullClock W) n 0) = true at h0
    rw [hbox0 n] at h0
    cases n <;> simp_all
  · intro hne e he
    fin_cases e
    · change (true ^^ recipSys.boxesAt (pairClock fullClock W) n 0) = true
      rw [hbox0 n]
      cases n
      · exact absurd rfl hne
      · rfl
    · simp [recipSys, mkMSys] at he
    · simp [recipSys, mkMSys] at he
    · simp [recipSys, mkMSys] at he

/-- **Logical Reciprocity (One-Way vs. Mutual Coupled Observers).**
On the 3-vertex connected system `recipSys` (`out = 0`):
1. **Isolated / One-Way Clock Source (`A`):** `A` stays on its synchronized baseline
   (`limit 1 = true`, `¬ IsHole 2` for `fullClock`), while its output clock
   equals `skipClock {0}` (`Con(T)`).
2. **One-Way Clock Recipient (`B` using `A`'s output):** `B` changes—
   `limit 1` flips `true → false` and vertex `2` ignites into a hole for both
   `fullClock` and `A`'s clock.
3. **Mutual Clocking (`A` and `B` using each other's outputs):** both endogenous
   clocks equal `skipClock {0}`, and **both** `A` and `B` flip `limit 1` from
   `true` to `false` and ignite vertex `2` into a hole simultaneously. -/
theorem logical_reciprocity :
    let W_iso : Bool → Clock := pairClock fullClock fullClock
    let clk_A_iso : Clock := fun n => recipSys.val W_iso n 0
    let W_oneway_B : Bool → Clock := pairClock fullClock clk_A_iso
    let W_mut_A : Bool → Clock := pairClock fullClock (coupledClockFromB recipSys 0 recipSys 0)
    let W_mut_B : Bool → Clock := pairClock fullClock (coupledClockFromA recipSys 0 recipSys 0)
    -- 1. Clock source A stays on its synchronized baseline
    (recipSys.limit W_iso 1 = true ∧ ¬ recipSys.IsHole W_iso fullClock 2) ∧
    -- 2. Clock recipient B ignites
    (recipSys.limit W_oneway_B 1 = false ∧
      recipSys.IsHole W_oneway_B fullClock 2 ∧
      recipSys.IsHole W_oneway_B clk_A_iso 2) ∧
    -- 3. Mutual clocking changes both A and B
    (recipSys.limit W_mut_A 1 = false ∧
      recipSys.IsHole W_mut_A fullClock 2 ∧
      recipSys.IsHole W_mut_A (coupledClockFromB recipSys 0 recipSys 0) 2 ∧
      recipSys.limit W_mut_B 1 = false ∧
      recipSys.IsHole W_mut_B fullClock 2 ∧
      recipSys.IsHole W_mut_B (coupledClockFromA recipSys 0 recipSys 0) 2) := by
  have hclk_iso : (fun n => recipSys.val (pairClock fullClock fullClock) n 0) = skipClock {0} :=
    funext (recipSys_val0_any fullClock)
  have hclk_mutB : coupledClockFromB recipSys 0 recipSys 0 = skipClock {0} := by
    funext n
    unfold coupledClockFromB
    rw [coupledValB_eq_val]
    exact recipSys_val0_any _ n
  have hclk_mutA : coupledClockFromA recipSys 0 recipSys 0 = skipClock {0} := by
    funext n
    unfold coupledClockFromA
    rw [coupledValA_eq_val]
    exact recipSys_val0_any _ n
  have hiso_cert : ∀ e, ¬ recipSys.boxAt (pairClock fullClock fullClock) e 1 ∨
      recipSys.lit (pairClock fullClock fullClock) e 1 := by decide
  have hiso_lim1 : recipSys.limit (pairClock fullClock fullClock) 1 = true := by
    rw [MSys.limit_eq_of_cert _ _ hiso_cert]; decide
  have hiso_nohole2 : ¬ recipSys.IsHole (pairClock fullClock fullClock) fullClock 2 := by
    rw [MSys.isHole_iff_of_cert _ _ _ hiso_cert]; decide
  have hcon_cert : ∀ e, ¬ recipSys.boxAt (pairClock fullClock (skipClock {0})) e 2 ∨
      recipSys.lit (pairClock fullClock (skipClock {0})) e 2 := by decide
  have hcon_lim1 : recipSys.limit (pairClock fullClock (skipClock {0})) 1 = false := by
    rw [MSys.limit_eq_of_cert _ _ hcon_cert]; decide
  have hcon_hole_full : recipSys.IsHole (pairClock fullClock (skipClock {0})) fullClock 2 := by
    rw [MSys.isHole_iff_of_cert _ _ _ hcon_cert]; decide
  have hcon_hole_skip : recipSys.IsHole (pairClock fullClock (skipClock {0})) (skipClock {0}) 2 := by
    rw [MSys.isHole_iff_of_cert _ _ _ hcon_cert]; decide
  dsimp only
  rw [hclk_iso, hclk_mutB, hclk_mutA]
  exact ⟨⟨hiso_lim1, hiso_nohole2⟩,
    ⟨hcon_lim1, hcon_hole_full, hcon_hole_skip⟩,
    ⟨hcon_lim1, hcon_hole_full, hcon_hole_skip, hcon_lim1, hcon_hole_full, hcon_hole_skip⟩⟩

/-! ### Section 3: Universal-Catalyst Theorem for Vacuum Immunity -/

/-- Edge-survival table obtained from frame `0` after firing clock `c` alone. -/
def frame0BoxesAfter {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (c : Bool) : E → Bool :=
  fun e => if S.clk e = c then (S.evalAt (fun _ => true) (S.tgt e) ^^ S.b e) else true

/-- Edge-survival table obtained from frame `0` after firing both clocks. -/
def frame0BoxesAfterBoth {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) : E → Bool :=
  fun e => S.evalAt (fun _ => true) (S.tgt e) ^^ S.b e

private theorem boxesAt_one_bimodal_empty {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) :
    S.boxesAt (bimodalClock ∅) 1 = frame0BoxesAfterBoth S := by
  funext e
  change (true && (!bimodalClock ∅ (S.clk e) 0 || (S.evalAt (fun _ => true) (S.tgt e) ^^ S.b e))) =
    frame0BoxesAfterBoth S e
  unfold frame0BoxesAfterBoth
  cases hc : S.clk e
  · simp [bimodalClock, fullClock]
  · simp [bimodalClock, skipClock]

private theorem boxesAt_one_bimodal_zero {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) :
    S.boxesAt (bimodalClock {0}) 1 = frame0BoxesAfter S false := by
  funext e
  change (true && (!bimodalClock {0} (S.clk e) 0 || (S.evalAt (fun _ => true) (S.tgt e) ^^ S.b e))) =
    frame0BoxesAfter S false e
  unfold frame0BoxesAfter
  cases S.clk e
  · simp [bimodalClock, fullClock]
  · simp [bimodalClock, skipClock]

private theorem boxesAt_one_swap_zero {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) :
    S.boxesAt (pairClock (skipClock {0}) fullClock) 1 = frame0BoxesAfter S true := by
  funext e
  change (true && (!pairClock (skipClock {0}) fullClock (S.clk e) 0 ||
      (S.evalAt (fun _ => true) (S.tgt e) ^^ S.b e))) = frame0BoxesAfter S true e
  unfold frame0BoxesAfter
  cases S.clk e
  · simp [pairClock, skipClock]
  · simp [pairClock, fullClock]

private theorem isInfinite_fullClock : IsInfinite fullClock :=
  fun k => ⟨k, le_rfl, rfl⟩

private theorem isInfinite_skipZero : IsInfinite (skipClock {0}) := fun k =>
  ⟨k + 1, Nat.le_succ k, by simp [skipClock]⟩

/-- **Universal-Catalyst Theorem for Vacuum Immunity.**
For any finite bimodal `MSys`, the following four conditions are equivalent:
1. **Universal immunity**: `stabM (pairClock W₀ W₁) = 0` for *every* clock pair
   `W₀, W₁ : Clock` (infinite or finite);
2. **Infinite-clock immunity**: `stabM (pairClock W₀ W₁) = 0` for every pair of
   infinite clocks;
3. **`Con(T)`-probe immunity**: `stabM = 0` on just the three concrete runs
   `(fullClock, fullClock)`, `(fullClock, skipClock {0})`, and
   `(skipClock {0}, fullClock)`;
4. **Decidable frame-0 criterion**: killing the failing frame-0 edges of clock
   `false`, clock `true`, or both simultaneously all preserve `evalAt (fun _ => true)`. -/
theorem vacuumImmune_tfae {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) :
    List.TFAE
      [ ∀ W₀ W₁ : Clock, S.stabM (pairClock W₀ W₁) = 0,
        ∀ W₀ W₁ : Clock, IsInfinite W₀ → IsInfinite W₁ → S.stabM (pairClock W₀ W₁) = 0,
        S.stabM (bimodalClock ∅) = 0 ∧
          S.stabM (bimodalClock {0}) = 0 ∧
          S.stabM (pairClock (skipClock {0}) fullClock) = 0,
        ∀ v : V,
          S.evalAt (frame0BoxesAfterBoth S) v = S.evalAt (fun _ => true) v ∧
          S.evalAt (frame0BoxesAfter S false) v = S.evalAt (fun _ => true) v ∧
          S.evalAt (frame0BoxesAfter S true) v = S.evalAt (fun _ => true) v ] := by
  have h12 : (∀ W₀ W₁ : Clock, S.stabM (pairClock W₀ W₁) = 0) →
      (∀ W₀ W₁ : Clock, IsInfinite W₀ → IsInfinite W₁ → S.stabM (pairClock W₀ W₁) = 0) :=
    fun h W₀ W₁ _ _ => h W₀ W₁
  have h23 : (∀ W₀ W₁ : Clock, IsInfinite W₀ → IsInfinite W₁ → S.stabM (pairClock W₀ W₁) = 0) →
      (S.stabM (bimodalClock ∅) = 0 ∧
        S.stabM (bimodalClock {0}) = 0 ∧
        S.stabM (pairClock (skipClock {0}) fullClock) = 0) := by
    intro h
    have hb0 : bimodalClock ∅ = pairClock fullClock fullClock := by
      funext c n; cases c <;> simp [bimodalClock, pairClock, fullClock, skipClock]
    have hb1 : bimodalClock {0} = pairClock fullClock (skipClock {0}) := by
      funext c n; cases c <;> rfl
    refine ⟨?_, ?_, h (skipClock {0}) fullClock isInfinite_skipZero isInfinite_fullClock⟩
    · rw [hb0]; exact h fullClock fullClock isInfinite_fullClock isInfinite_fullClock
    · rw [hb1]; exact h fullClock (skipClock {0}) isInfinite_fullClock isInfinite_skipZero
  have h34 : (S.stabM (bimodalClock ∅) = 0 ∧
        S.stabM (bimodalClock {0}) = 0 ∧
        S.stabM (pairClock (skipClock {0}) fullClock) = 0) →
      (∀ v : V,
        S.evalAt (frame0BoxesAfterBoth S) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S false) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S true) v = S.evalAt (fun _ => true) v) := by
    classical
    rintro ⟨h0, h1, h2⟩ v
    have hval1_eq_0 : ∀ W : Bool → Clock, S.stabM W = 0 → S.val W 1 v = S.val W 0 v := by
      intro W hs
      have hspec := Nat.find_spec (S.eventually_eq_limit W)
      change ∀ n, S.stabM W ≤ n → ∀ u, S.val W n u = S.limit W u at hspec
      rw [hs] at hspec
      rw [hspec 1 (Nat.zero_le 1) v, hspec 0 le_rfl v]
    have e0 := hval1_eq_0 (bimodalClock ∅) h0
    have e1 := hval1_eq_0 (bimodalClock {0}) h1
    have e2 := hval1_eq_0 (pairClock (skipClock {0}) fullClock) h2
    unfold MSys.val at e0 e1 e2
    rw [boxesAt_one_bimodal_empty] at e0
    rw [boxesAt_one_bimodal_zero] at e1
    rw [boxesAt_one_swap_zero] at e2
    exact ⟨e0, e1, e2⟩
  have h41 : (∀ v : V,
        S.evalAt (frame0BoxesAfterBoth S) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S false) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S true) v = S.evalAt (fun _ => true) v) →
      (∀ W₀ W₁ : Clock, S.stabM (pairClock W₀ W₁) = 0) := by
    classical
    intro h4 W₀ W₁
    let W := pairClock W₀ W₁
    let val₀ : V → Bool := S.evalAt (fun _ => true)
    let t₀ : ℕ → Bool := fun n => decide (∃ j < n, W₀ j = true)
    let t₁ : ℕ → Bool := fun n => decide (∃ j < n, W₁ j = true)
    have hstep_eval : ∀ n : ℕ,
        (∀ e : E, S.boxesAt W n e =
          if (if S.clk e then t₁ n else t₀ n) then (val₀ (S.tgt e) ^^ S.b e) else true) →
        S.evalAt (S.boxesAt W n) = val₀ := by
      intro n hbox
      cases ht0 : t₀ n <;> cases ht1 : t₁ n
      · have hfn : S.boxesAt W n = fun _ => true := by
          funext e; rw [hbox e, ht0, ht1]; cases S.clk e <;> rfl
        rw [hfn]
      · have hfn : S.boxesAt W n = frame0BoxesAfter S true := by
          funext e; rw [hbox e, ht0, ht1]; cases hc : S.clk e <;> simp [frame0BoxesAfter, hc, val₀]
        rw [hfn]; funext v; exact (h4 v).2.2
      · have hfn : S.boxesAt W n = frame0BoxesAfter S false := by
          funext e; rw [hbox e, ht0, ht1]; cases hc : S.clk e <;> simp [frame0BoxesAfter, hc, val₀]
        rw [hfn]; funext v; exact (h4 v).2.1
      · have hfn : S.boxesAt W n = frame0BoxesAfterBoth S := by
          funext e; rw [hbox e, ht0, ht1]; cases S.clk e <;> rfl
        rw [hfn]; funext v; exact (h4 v).1
    have hboxes_inv : ∀ n : ℕ, ∀ e : E, S.boxesAt W n e =
        if (if S.clk e then t₁ n else t₀ n) then (val₀ (S.tgt e) ^^ S.b e) else true := by
      intro n
      induction n with
      | zero =>
        intro e
        have ht0 : t₀ 0 = false := by simp [t₀]
        have ht1 : t₁ 0 = false := by simp [t₁]
        rw [ht0, ht1]; cases S.clk e <;> rfl
      | succ m ih =>
        intro e
        have heval : S.evalAt (S.boxesAt W m) = val₀ := hstep_eval m ih
        change (S.boxesAt W m e && (!W (S.clk e) m || (S.evalAt (S.boxesAt W m) (S.tgt e) ^^ S.b e))) = _
        rw [ih e, heval]
        have ht0_succ : t₀ (m + 1) = (t₀ m || W₀ m) := by
          rw [Bool.eq_iff_iff]
          simp only [t₀, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj, hjw⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hjw⟩
            · exact Or.inr hjw
          · rintro (⟨j, hj, hjw⟩ | hmw)
            · exact ⟨j, Nat.lt_succ_of_lt hj, hjw⟩
            · exact ⟨m, Nat.lt_succ_self m, hmw⟩
        have ht1_succ : t₁ (m + 1) = (t₁ m || W₁ m) := by
          rw [Bool.eq_iff_iff]
          simp only [t₁, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj, hjw⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hjw⟩
            · exact Or.inr hjw
          · rintro (⟨j, hj, hjw⟩ | hmw)
            · exact ⟨j, Nat.lt_succ_of_lt hj, hjw⟩
            · exact ⟨m, Nat.lt_succ_self m, hmw⟩
        cases hc : S.clk e
        · simp only [Bool.false_eq_true, ↓reduceIte, W, pairClock, ht0_succ]
          cases t₀ m <;> cases W₀ m <;> cases (val₀ (S.tgt e) ^^ S.b e) <;> rfl
        · simp only [↓reduceIte, W, pairClock, ht1_succ]
          cases t₁ m <;> cases W₁ m <;> cases (val₀ (S.tgt e) ^^ S.b e) <;> rfl
    have hval_const : ∀ n v, S.val W n v = val₀ v := fun n v => by
      unfold MSys.val
      rw [hstep_eval n (hboxes_inv n)]
    apply Nat.eq_zero_of_le_zero
    refine Nat.find_min' (S.eventually_eq_limit W) fun n _ v => ?_
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex W v
    rw [← hN N le_rfl, hval_const n v, hval_const N v]
  have hmem : ∀ P ∈ [∀ W₀ W₁ : Clock, S.stabM (pairClock W₀ W₁) = 0,
      ∀ W₀ W₁ : Clock, IsInfinite W₀ → IsInfinite W₁ → S.stabM (pairClock W₀ W₁) = 0,
      S.stabM (bimodalClock ∅) = 0 ∧
        S.stabM (bimodalClock {0}) = 0 ∧
        S.stabM (pairClock (skipClock {0}) fullClock) = 0,
      ∀ v : V,
        S.evalAt (frame0BoxesAfterBoth S) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S false) v = S.evalAt (fun _ => true) v ∧
        S.evalAt (frame0BoxesAfter S true) v = S.evalAt (fun _ => true) v],
      (∀ W₀ W₁ : Clock, S.stabM (pairClock W₀ W₁) = 0) ↔ P := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨h12, fun h => h41 (h34 (h23 h))⟩
    · exact ⟨fun h => h23 (h12 h), fun h => h41 (h34 h)⟩
    · exact ⟨fun h => h34 (h23 (h12 h)), h41⟩
  intro x hx y hy
  exact (hmem x hx).symm.trans (hmem y hy)

/-- Nontrivial two-clock catalytically immune vacuum:
- `x0 ↔ ⊤`
- `x1 ↔ ¬□₀ x0 ∧ □₀(¬x0) ∧ □₁(¬x0)`
Both clock-`false` and clock-`true` carry edges that genuinely die on their
first tick, yet the surviving `¬□₀ x0` pins `x1 = false` across every clock pair. -/
def immuneVacuumSys : MSys (Fin 2) (Fin 3) Bool :=
  mkMSys
    [ (1, 0, true,  false, false),
      (1, 0, false, true,  false),
      (1, 0, false, true,  true) ]
    (fun | 0 => false | 1 => false)

/-- `immuneVacuumSys` uses both clocks with genuinely dying edges on each, yet
is universally immune (`stabM = 0`) against every clock pair `(W₀, W₁)`. -/
theorem immuneVacuumSys_nontrivial_immune :
    (∃ e : Fin 3, immuneVacuumSys.clk e = false ∧ frame0BoxesAfterBoth immuneVacuumSys e = false) ∧
    (∃ e : Fin 3, immuneVacuumSys.clk e = true ∧ frame0BoxesAfterBoth immuneVacuumSys e = false) ∧
    ∀ W₀ W₁ : Clock, immuneVacuumSys.stabM (pairClock W₀ W₁) = 0 := by
  have h4 : ∀ v : Fin 2,
      immuneVacuumSys.evalAt (frame0BoxesAfterBoth immuneVacuumSys) v =
        immuneVacuumSys.evalAt (fun _ => true) v ∧
      immuneVacuumSys.evalAt (frame0BoxesAfter immuneVacuumSys false) v =
        immuneVacuumSys.evalAt (fun _ => true) v ∧
      immuneVacuumSys.evalAt (frame0BoxesAfter immuneVacuumSys true) v =
        immuneVacuumSys.evalAt (fun _ => true) v := by decide
  have himm : ∀ W₀ W₁ : Clock, immuneVacuumSys.stabM (pairClock W₀ W₁) = 0 :=
    ((vacuumImmune_tfae immuneVacuumSys).out 4 1).mp h4
  exact ⟨⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, himm⟩

/-! ### Section 4: Sawtooth Currency Transduction on the 1-Bit Seed Ledger -/

namespace Heyting

/-- Scaled absolute imbalance of an empirical frequency `p ∈ [0, 1]`,
measured in nats (`|1 - 2p| · log 2`). -/
noncomputable def seedBias (p : ℝ) : ℝ :=
  |1 - 2 * p| * Real.log 2

/-- Binary Shannon entropy `H(p) = -p log p - (1 - p) log (1 - p)` in nats. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

/-- Empirical true-frequency of vertex `v` along a finite chain `c : Fin (N + 1) → W`. -/
noncomputable def chainFreq {W V : Type*} {N : ℕ} (F : HFrame W) (S : HSys V)
    (c : Fin (N + 1) → W) (v : V) : ℝ := by
  classical
  exact ((Finset.univ.filter fun k : Fin (N + 1) => S.val F (c k) v).card : ℝ) / (N + 1 : ℝ)

/-- **1-Bit Seed Ledger Lower Bound.** For every `p ∈ [0, 1]`,
`seedBias p + binEntropy p ≥ Real.log 2`, with equality at `p = 0`, `p = 1/2`,
and `p = 1`. -/
theorem seed_bit_conservation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log 2 ≤ seedBias p + binEntropy p := by
  have hlog_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  have hhalf_le : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
      Real.log 2 ≤ (1 - 2 * q) * Real.log 2 + binEntropy q := by
    intro q hq0 hqhalf
    have hw1 : (0 : ℝ) ≤ 1 - 2 * q := by linarith
    have hw2 : (0 : ℝ) ≤ 2 * q := by linarith
    have hwsum : (1 - 2 * q) + 2 * q = 1 := by ring
    have hq_eq : (1 - 2 * q) * (0 : ℝ) + (2 * q) * (1 / 2 : ℝ) = q := by ring
    have h1q_eq : (1 - 2 * q) * (1 : ℝ) + (2 * q) * (1 / 2 : ℝ) = 1 - q := by ring
    have hc1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hw1 hw2 hwsum
    have hc2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hw1 hw2 hwsum
    simp only [smul_eq_mul] at hc1 hc2
    rw [hq_eq, Real.negMulLog_zero, hlog_half] at hc1
    rw [h1q_eq, Real.negMulLog_one, hlog_half] at hc2
    unfold binEntropy
    linarith
  by_cases hle : p ≤ 1 / 2
  · have habs : |1 - 2 * p| = 1 - 2 * p := abs_of_nonneg (by linarith)
    unfold seedBias
    rw [habs]
    exact hhalf_le p hp0 hle
  · have hq0 : 0 ≤ 1 - p := by linarith
    have hqhalf : 1 - p ≤ 1 / 2 := by linarith
    have habs : |1 - 2 * p| = 1 - 2 * (1 - p) := by
      rw [abs_of_neg (by linarith)]; ring
    have hsym : binEntropy p = binEntropy (1 - p) := by
      unfold binEntropy; ring_nf
    unfold seedBias
    rw [habs, hsym]
    exact hhalf_le (1 - p) hq0 hqhalf

private theorem acc_of_chain_lt {W : Type*} {N : ℕ} (F : HFrame W)
    (c : Fin (N + 1) → W) (hchain : ∀ j : Fin N, F.acc (c j.succ) (c j.castSucc))
    {i j : Fin (N + 1)} (hij : i.1 < j.1) :
    F.acc (c j) (c i) := by
  have hstep : ∀ k (hk : k < N + 1), i.1 < k → F.acc (c ⟨k, hk⟩) (c i) := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk hlt
      have hacc_step := hchain ⟨k, by omega⟩
      by_cases heq : i.1 = k
      · have hi : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hi]
        exact hacc_step
      · exact F.acc_trans hacc_step (ih (by omega) (by omega))
  exact hstep j.1 j.2 hij

private theorem goedel_val_iff' {W : Type*} (F : HFrame W) (w : W) :
    (toHSys goedelMSys).val F w () ↔
      ∀ w', F.le w w' → ¬ ∀ u, F.acc w' u → (toHSys goedelMSys).val F u () := by
  rw [HSys.val_iff]
  change (toHSys goedelMSys).evalAt F w
    (HBody.conjL (((Finset.univ.filter fun e : Unit => goedelMSys.src e = ()).toList).map fun _ =>
      HBody.neg (.box false false ()))) ↔ _
  rw [HSys.evalAt_conjL]
  constructor
  · intro h
    exact h _ (List.mem_map.mpr ⟨(), Finset.mem_toList.mpr (by simp [goedelMSys]), rfl⟩)
  · intro h φ hφ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact h

/-- **Flat Heyting Gödel Rigidity & Bias Dominance.**
On any flat (`acc`-preserving along `≤`) Heyting–GL frame `F` and any
`acc`-chain `c : Fin (N + 1) → W`:
1. classical negation `g(c k) ↔ ¬ □_i g(c k)` holds at every point of the chain;
2. `g` is `False` at **at most one** point of the chain (`falseCount ≤ 1`);
3. `chainFreq F (toHSys goedelMSys) c () ≥ N / (N + 1)`;
4. for `1 ≤ N`, `seedBias (chainFreq ...) ≥ ((N - 1) / (N + 1)) * Real.log 2`
   (asymptotically 100% bias / 0% entropy as `N → ∞`). -/
theorem flat_goedel_bias_dominates {W : Type*} {N : ℕ} (F : HFrame W) (hflat : F.IsFlat)
    (c : Fin (N + 1) → W) (hchain : ∀ j : Fin N, F.acc (c j.succ) (c j.castSucc)) :
    (∀ k : Fin (N + 1),
      (toHSys goedelMSys).val F (c k) () ↔
        ¬ (toHSys goedelMSys).evalAt F (c k) (.box false false ())) ∧
    (∀ i j : Fin (N + 1),
      ¬ (toHSys goedelMSys).val F (c i) () → ¬ (toHSys goedelMSys).val F (c j) () → i = j) ∧
    ((N : ℝ) / (N + 1 : ℝ) ≤ chainFreq F (toHSys goedelMSys) c ()) ∧
    (1 ≤ N → ((N - 1 : ℝ) / (N + 1 : ℝ)) * Real.log 2 ≤
      seedBias (chainFreq F (toHSys goedelMSys) c ())) := by
  classical
  have hclassical : ∀ k : Fin (N + 1),
      (toHSys goedelMSys).val F (c k) () ↔
        ¬ (toHSys goedelMSys).evalAt F (c k) (.box false false ()) := by
    intro k
    rw [goedel_val_iff']
    constructor
    · intro h hbox
      exact h (c k) (F.le_refl _) hbox
    · intro hnot w' hle hbox
      apply hnot
      intro u hu
      exact hbox u (hflat hle hu)
  have hatmost1 : ∀ i j : Fin (N + 1),
      ¬ (toHSys goedelMSys).val F (c i) () → ¬ (toHSys goedelMSys).val F (c j) () → i = j := by
    intro i j hni hnj
    by_contra hne
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · apply hnj
      rw [hclassical j]
      intro hbox
      exact hni (hbox (c i) (acc_of_chain_lt F c hchain hlt))
    · apply hni
      rw [hclassical i]
      intro hbox
      exact hnj (hbox (c j) (acc_of_chain_lt F c hchain hlt))
  let Tset := Finset.univ.filter fun k : Fin (N + 1) => (toHSys goedelMSys).val F (c k) ()
  let Fset := Finset.univ.filter fun k : Fin (N + 1) => ¬ (toHSys goedelMSys).val F (c k) ()
  have hF_le : Fset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hatmost1 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsum : Tset.card + Fset.card = N + 1 := by
    have hunion : Tset ∪ Fset = Finset.univ := by
      ext k; simp [Tset, Fset, em]
    have hdisj : Disjoint Tset Fset := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hT_ge : N ≤ Tset.card := by omega
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hfreq_ge : (N : ℝ) / (N + 1 : ℝ) ≤ chainFreq F (toHSys goedelMSys) c () := by
    unfold chainFreq
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
    exact_mod_cast hT_ge
  have hbias_ge : 1 ≤ N →
      ((N - 1 : ℝ) / (N + 1 : ℝ)) * Real.log 2 ≤ seedBias (chainFreq F (toHSys goedelMSys) c ()) := by
    intro hN1
    unfold seedBias
    have hlog_pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos
    have h2p : 2 * ((N : ℝ) / (N + 1 : ℝ)) - 1 = (N - 1 : ℝ) / (N + 1 : ℝ) := by
      field_simp
      ring
    have hge_neg : (N - 1 : ℝ) / (N + 1 : ℝ) ≤ 2 * chainFreq F (toHSys goedelMSys) c () - 1 := by
      rw [← h2p]
      linarith
    have habs : 2 * chainFreq F (toHSys goedelMSys) c () - 1 ≤
        |1 - 2 * chainFreq F (toHSys goedelMSys) c ()| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans hge_neg habs
  exact ⟨hclassical, hatmost1, hfreq_ge, hbias_ge⟩

/-- **Sawtooth Currency Transduction.**
For every `m : ℕ`, on the ruler-locked frame `sawtoothFrame (2 * m + 1)`:
1. Exact Ruler Lock (`□_c^n ⊥ ↔ □_i^n ⊥`) holds at every world and every `n : ℕ`;
2. along `sawtoothR (2 * m + 1)`, the Gödel sentence `goedelMSys` achieves
   exact empirical frequency `1 / 2`;
3. its empirical-frequency ledger attains the lower bound with `seedBias = 0`
   and `binEntropy = Real.log 2` (maximal binary marginal entropy). -/
theorem sawtooth_currency_transduction (m : ℕ) :
    (sawtoothFrame (2 * m + 1)).HasRulerLock ∧
    chainFreq (sawtoothFrame (2 * m + 1)) (toHSys goedelMSys) (sawtoothR (2 * m + 1)) () = 1 / 2 ∧
    seedBias (chainFreq (sawtoothFrame (2 * m + 1)) (toHSys goedelMSys) (sawtoothR (2 * m + 1)) ()) = 0 ∧
    binEntropy (chainFreq (sawtoothFrame (2 * m + 1)) (toHSys goedelMSys) (sawtoothR (2 * m + 1)) ()) =
      Real.log 2 := by
  classical
  obtain ⟨hruler, _, hval, _⟩ := sawtooth_shatters_interval_law (2 * m + 1)
  have hcard : (Finset.univ.filter fun k : Fin (2 * m + 2) =>
      (toHSys goedelMSys).val (sawtoothFrame (2 * m + 1)) (sawtoothR (2 * m + 1) k) ()).card =
      m + 1 := by
    have hbij : (Finset.univ.filter fun k : Fin (2 * m + 2) =>
        (toHSys goedelMSys).val (sawtoothFrame (2 * m + 1)) (sawtoothR (2 * m + 1) k) ()) =
      Finset.univ.image (fun j : Fin (m + 1) => (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 2))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hval k]
      constructor
      · intro hodd
        refine ⟨⟨k.1 / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (k.1 / 2) + 1 = k.1
        omega
      · rintro ⟨j, rfl⟩
        change (2 * j.1 + 1) % 2 = 1
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hv : 2 * a.1 + 1 = 2 * b.1 + 1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  have hfreq : chainFreq (sawtoothFrame (2 * m + 1)) (toHSys goedelMSys) (sawtoothR (2 * m + 1)) () =
      1 / 2 := by
    unfold chainFreq
    rw [hcard]
    push_cast
    have hne : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hbias : seedBias (1 / 2 : ℝ) = 0 := by
    unfold seedBias
    norm_num
  have hent : binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    unfold binEntropy Real.negMulLog
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, one_div, Real.log_inv]
    ring
  refine ⟨hruler, hfreq, ?_, ?_⟩
  · rw [hfreq, hbias]
  · rw [hfreq, hent]

end Heyting

end Parallaxis
