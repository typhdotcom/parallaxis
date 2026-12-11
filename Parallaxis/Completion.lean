module

public import Parallaxis.TimeWarp
public import Parallaxis.Witnesses
public import Parallaxis.General

/-!
# Synchronization Dichotomy (`parallaxis_tfae`) & Clock-Skew Error Correction

This module caps the 1D classical multi-clock hierarchy by upgrading existential
two-clock witnesses into exact characterizations over *arbitrary* pairs of
infinite clocks `(W₀, W₁)`, together with a sharp multi-clock error-correction
threshold:

1. **Synchronization Dichotomy (`parallaxis_tfae`)**: for any two infinite
   clocks `W₀, W₁ : Clock`, the following five conditions are equivalent
   (`List.TFAE`):
   - `W₀ ≠ W₁` (desynchronization at some level);
   - existence of a bimodal `MSys` whose limit flips relative to synchronized `W₀`;
   - existence of a bimodal `MSys` whose `W₀`-hole status changes;
   - existence of a bimodal `MSys` whose `W₁`-hole status changes;
   - existence of a bimodal `MGSys` whose `activeChanges` strictly exceeds the
     universal single-clock ceiling `|V| + 1`.
   The reverse arrows collapse at the synchronous vacuum `W₀ = W₁` via
   `Parallaxis.TimeWarp` and `MGSys.card_activeChanges_le_clock_mul_succ`; the
   forward arrows construct a `k`-tick delay chain up to the first disagreement
   `m₀` (`k = ticks W₀ m₀`) feeding a 3-vertex phase detector (`MSys`) and a
   `(k + 1)`-vertex `k + 3`-change `MGSys`.
2. **Exact Vacuum-Ignition Characterization (`vacuumIgnition_iff_firstTick_ne`)**:
   a dead-vacuum synchronized system (`stabM (fun _ => W₀) = 0`) can be ignited
   (`stabM (pairClock W₀ W₁) > 0`) **if and only if** the two infinite clocks
   disagree on their very first tick (`firstTick W₀ ≠ firstTick W₁`).
3. **Clock-Skew Error-Correction Threshold (`majEncode_exact_recovery`,
   `majEncode_freezes_at_threshold`)**: majority-encoding any single-clock
   `MGSys V Unit` across `2 * t + 1` clocks preserves the exact vertex trace
   whenever at most `t` entire clock functions disagree with `W_ref`
   (`rogueCount W_ref W ≤ t`, even if rogue clocks are finite/frozen),
   while `t + 1` frozen clocks freeze the encoded system permanently at frame `0`.
   Trace equality preserves stabilization and limits where defined; comparisons
   of provability or holes must also keep the observing clock fixed.
-/

@[expose] public section

namespace Parallaxis

open MSys

/-- Bimodal clock family pairing `W₀` (clock `false`) and `W₁` (clock `true`). -/
def pairClock (W₀ W₁ : Clock) : Bool → Clock
  | false => W₀
  | true => W₁

/-- Flip the clock tag on every edge of a bimodal `MSys`. -/
def swapClocks {V E : Type*} (S : MSys V E Bool) : MSys V E Bool where
  src := S.src
  tgt := S.tgt
  a := S.a
  b := S.b
  clk e := !S.clk e
  ν := S.ν

/-- Flip the clock index of a bimodal `MGSys`. -/
def swapClocksMG {V : Type*} (G : MGSys V Bool) : MGSys V Bool where
  f v boxes := G.f v fun w c b => boxes w (!c) b

private theorem swapClocks_boxesAt {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W₀ W₁ : Clock) :
    ∀ n : ℕ, (swapClocks S).boxesAt (pairClock W₀ W₁) n = S.boxesAt (pairClock W₁ W₀) n
  | 0 => rfl
  | n + 1 => by
    have ih := swapClocks_boxesAt S W₀ W₁ n
    funext e
    change ((swapClocks S).boxesAt (pairClock W₀ W₁) n e &&
      (!pairClock W₀ W₁ (!S.clk e) n ||
        (MSys.evalAt (swapClocks S) ((swapClocks S).boxesAt (pairClock W₀ W₁) n) (S.tgt e) ^^ S.b e))) = _
    rw [ih]
    have hclk : pairClock W₀ W₁ (!S.clk e) n = pairClock W₁ W₀ (S.clk e) n := by
      cases S.clk e <;> rfl
    rw [hclk]
    rfl

theorem swapClocks_val {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W₀ W₁ : Clock) (n : ℕ) (v : V) :
    (swapClocks S).val (pairClock W₀ W₁) n v = S.val (pairClock W₁ W₀) n v := by
  unfold MSys.val
  rw [swapClocks_boxesAt]
  rfl

theorem swapClocks_val_sync {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W : Clock) (n : ℕ) (v : V) :
    (swapClocks S).val (fun _ => W) n v = S.val (fun _ => W) n v := by
  have h1 : (fun _ : Bool => W) = pairClock W W := by funext c; cases c <;> rfl
  rw [h1]
  exact swapClocks_val S W W n v

theorem swapClocks_limit {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W₀ W₁ : Clock) (v : V) :
    (swapClocks S).limit (pairClock W₀ W₁) v = S.limit (pairClock W₁ W₀) v := by
  obtain ⟨N₁, hN₁⟩ := (swapClocks S).eventually_eq_limit_vertex (pairClock W₀ W₁) v
  obtain ⟨N₂, hN₂⟩ := S.eventually_eq_limit_vertex (pairClock W₁ W₀) v
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _), ← hN₂ N (le_max_right _ _)]
  exact swapClocks_val S W₀ W₁ N v

theorem swapClocks_isHole {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W₀ W₁ K : Clock) (v : V) :
    (swapClocks S).IsHole (pairClock W₀ W₁) K v ↔ S.IsHole (pairClock W₁ W₀) K v := by
  unfold MSys.IsHole MSys.Provable
  rw [swapClocks_limit]
  simp only [swapClocks_val]

private theorem swapClocksMG_boxesAt {V : Type*} (G : MGSys V Bool) (W₀ W₁ : Clock) :
    ∀ n w c b,
      (swapClocksMG G).boxesAt (pairClock W₀ W₁) n w c b =
        G.boxesAt (pairClock W₁ W₀) n w (!c) b
  | 0, _, _, _ => rfl
  | n + 1, w, c, b => by
    have ih_pt := swapClocksMG_boxesAt G W₀ W₁ n w c b
    have ih_fn : (fun w' c' b' => (swapClocksMG G).boxesAt (pairClock W₀ W₁) n w' (!c') b') =
        G.boxesAt (pairClock W₁ W₀) n := by
      funext w' c' b'
      rw [swapClocksMG_boxesAt G W₀ W₁ n w' (!c') b', Bool.not_not]
    change ((swapClocksMG G).boxesAt (pairClock W₀ W₁) n w c b &&
      (!pairClock W₀ W₁ c n ||
        (G.f w (fun w' c' b' => (swapClocksMG G).boxesAt (pairClock W₀ W₁) n w' (!c') b') ^^ b))) = _
    rw [ih_pt, ih_fn]
    have hclk : pairClock W₀ W₁ c n = pairClock W₁ W₀ (!c) n := by cases c <;> rfl
    rw [hclk]
    rfl

theorem swapClocksMG_val {V : Type*} (G : MGSys V Bool) (W₀ W₁ : Clock) (n : ℕ) (v : V) :
    (swapClocksMG G).val (pairClock W₀ W₁) n v = G.val (pairClock W₁ W₀) n v := by
  change G.f v (fun w c b => (swapClocksMG G).boxesAt (pairClock W₀ W₁) n w (!c) b) =
    G.f v (G.boxesAt (pairClock W₁ W₀) n)
  apply congrArg (G.f v)
  funext w c b
  rw [swapClocksMG_boxesAt, Bool.not_not]

theorem swapClocksMG_activeChanges {V : Type*} [Fintype V]
    (G : MGSys V Bool) (W₀ W₁ : Clock) (N : ℕ) :
    (swapClocksMG G).activeChanges (pairClock W₀ W₁) N =
      G.activeChanges (pairClock W₁ W₀) N := by
  unfold MGSys.activeChanges
  congr 1
  ext m
  simp only [Finset.mem_filter, swapClocksMG_val]

/-! ### Synchronized 2-clock `MGSys` collapses to single-clock ceiling `|V| + 1` -/

/-- Collapse a bimodal `MGSys V Bool` to a single-clock `MGSys V Unit`. -/
def collapseMG {V : Type*} (G : MGSys V Bool) : MGSys V Unit where
  f v boxes := G.f v fun w _ b => boxes w () b

private theorem collapseMG_boxesAt {V : Type*} (G : MGSys V Bool) (W : Clock) :
    ∀ n w c b,
      G.boxesAt (fun _ => W) n w c b = (collapseMG G).boxesAt (fun _ => W) n w () b
  | 0, _, _, _ => rfl
  | n + 1, w, c, b => by
    have ih : G.boxesAt (fun _ => W) n =
        fun w' _ b' => (collapseMG G).boxesAt (fun _ => W) n w' () b' := by
      funext w' c' b'
      exact collapseMG_boxesAt G W n w' c' b'
    change (G.boxesAt (fun _ => W) n w c b && (!W n || (G.f w (G.boxesAt (fun _ => W) n) ^^ b))) = _
    rw [ih]
    rfl

theorem MGSys.card_activeChanges_sync_le {V : Type*} [Fintype V]
    (G : MGSys V Bool) (W : Clock) (N : ℕ) :
    G.activeChanges (fun _ => W) N ≤ Fintype.card V + 1 := by
  have hval : ∀ n v, G.val (fun _ => W) n v = (collapseMG G).val (fun _ => W) n v := by
    intro n v
    change G.f v (G.boxesAt (fun _ => W) n) =
      G.f v (fun w _ b => (collapseMG G).boxesAt (fun _ => W) n w () b)
    apply congrArg (G.f v)
    funext w c b
    exact collapseMG_boxesAt G W n w c b
  have hchg : G.activeChanges (fun _ => W) N = (collapseMG G).activeChanges (fun _ => W) N := by
    unfold MGSys.activeChanges
    congr 1
    ext m
    simp only [Finset.mem_filter, hval]
  rw [hchg]
  have h := (collapseMG G).card_activeChanges_le_clock_mul_succ (fun _ => W) N
  simpa using h

/-! ### Synchronized `MSys` invariance between any two infinite clocks -/

/-- Collapse a bimodal `MSys V E Bool` to a single-clock `MSys V E Unit`. -/
def collapseMSys {V E : Type*} (S : MSys V E Bool) : MSys V E Unit where
  src := S.src
  tgt := S.tgt
  a := S.a
  b := S.b
  clk _ := ()
  ν := S.ν

private theorem collapseMSys_boxesAt {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W : Clock) :
    ∀ n, S.boxesAt (fun _ => W) n = (collapseMSys S).boxesAt (constClock W) n
  | 0 => rfl
  | n + 1 => by
    have ih := collapseMSys_boxesAt S W n
    funext e
    change (S.boxesAt (fun _ => W) n e &&
      (!W n || (MSys.evalAt S (S.boxesAt (fun _ => W) n) (S.tgt e) ^^ S.b e))) = _
    rw [ih]
    rfl

private theorem collapseMSys_val {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (W : Clock) (n : ℕ) (v : V) :
    S.val (fun _ => W) n v = (collapseMSys S).val1 W n v := by
  unfold MSys.val MSys.val1
  rw [collapseMSys_boxesAt]
  rfl

theorem sync_limit_eq_of_isInfinite {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁) (v : V) :
    S.limit (fun _ => W₁) v = S.limit (fun _ => W₀) v := by
  have hlim : ∀ W, IsInfinite W →
      S.limit (fun _ => W) v = (collapseMSys S).limit (constClock fullClock) v := by
    intro W hW
    obtain ⟨N₁, hN₁⟩ := S.eventually_eq_limit_vertex (fun _ => W) v
    obtain ⟨N₂, hN₂⟩ := (collapseMSys S).eventually_eq_limit_vertex (constClock W) v
    let N := max N₁ N₂
    have heq : S.limit (fun _ => W) v = (collapseMSys S).limit (constClock W) v := by
      rw [← hN₁ N (le_max_left _ _), ← hN₂ N (le_max_right _ _)]
      exact collapseMSys_val S W N v
    rw [heq]
    exact (collapseMSys S).limit_eq_of_isInfinite hW v
  rw [hlim W₁ h₁, hlim W₀ h₀]

theorem sync_isHole_iff_of_isInfinite {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁) (v : V) :
    S.IsHole (fun _ => W₁) W₁ v ↔ S.IsHole (fun _ => W₀) W₀ v := by
  have hhole : ∀ W, IsInfinite W →
      (S.IsHole (fun _ => W) W v ↔ (collapseMSys S).IsHole (constClock fullClock) fullClock v) := by
    intro W hW
    have h1 : S.IsHole (fun _ => W) W v ↔ (collapseMSys S).IsHole (constClock W) W v := by
      unfold MSys.IsHole MSys.Provable
      have hlim : S.limit (fun _ => W) v = (collapseMSys S).limit (constClock W) v := by
        obtain ⟨N₁, hN₁⟩ := S.eventually_eq_limit_vertex (fun _ => W) v
        obtain ⟨N₂, hN₂⟩ := (collapseMSys S).eventually_eq_limit_vertex (constClock W) v
        let N := max N₁ N₂
        rw [← hN₁ N (le_max_left _ _), ← hN₂ N (le_max_right _ _)]
        exact collapseMSys_val S W N v
      rw [hlim]
      simp only [collapseMSys_val]
      rfl
    rw [h1]
    exact (collapseMSys S).isHole_iff_of_isInfinite hW v
  rw [hhole W₁ h₁, hhole W₀ h₀]

/-! ### Tick-count helpers -/

private theorem ticks_zero_eq (W : Clock) : ticks W 0 = 0 := by
  simp [ticks]

private theorem ticks_succ_eq (W : Clock) (n : ℕ) :
    ticks W (n + 1) = ticks W n + if W n = true then 1 else 0 := by
  unfold ticks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private theorem ticks_le_of_le {W : Clock} {m n : ℕ} (h : m ≤ n) :
    ticks W m ≤ ticks W n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [ticks_succ_eq]
    omega

private theorem ticks_lt_of_lt_tick {W : Clock} {m n : ℕ} (hmn : m < n) (hm : W m = true) :
    ticks W m < ticks W n := by
  have h1 : ticks W (m + 1) = ticks W m + 1 := by rw [ticks_succ_eq]; simp [hm]
  have h2 : ticks W (m + 1) ≤ ticks W n := ticks_le_of_le hmn
  omega

private theorem exists_tick_gt {W : Clock} (hW : IsInfinite W) (m : ℕ) :
    ∃ n, m < n ∧ W n = true := by
  obtain ⟨n, hn, hWn⟩ := hW (m + 1)
  exact ⟨n, by omega, hWn⟩

/-! ### Delay-Detector `MSys` (`k`-tick chain + 3-vertex detector `(p, q, h)`) -/

/-- Direct `(k + 4)`-vertex, `(k + 4)`-edge delay-detector bimodal `MSys`:
- Edge `e < k`: `(e + 1 → e, a = true, b = true, clk = false)` (`d_{e+1} ↔ ¬Box₀(¬d_e)`)
- Edge `k`: `(k + 1 → k, a = true, b = true, clk = false)` (`¬Box₀(¬d_k)` on `p`)
- Edge `k + 1`: `(k + 1 → k, a = false, b = true, clk = true)` (`Box₁(¬d_k)` on `p`)
- Edge `k + 2`: `(k + 2 → k + 1, a = false, b = false, clk = true)` (`q ↔ Box₁(p)`)
- Edge `k + 3`: `(k + 3 → k + 2, a = true, b = false, clk = false)` (`h ↔ ¬Box₀(q)`) -/
def delayDetectorMSys (k : ℕ) : MSys (Fin (k + 4)) (Fin (k + 4)) Bool where
  src e :=
    if h : e.1 < k then ⟨e.1 + 1, by omega⟩
    else if e.1 = k then ⟨k + 1, by omega⟩
    else if e.1 = k + 1 then ⟨k + 1, by omega⟩
    else if e.1 = k + 2 then ⟨k + 2, by omega⟩
    else ⟨k + 3, by omega⟩
  tgt e :=
    if h : e.1 < k then ⟨e.1, by omega⟩
    else if e.1 = k then ⟨k, by omega⟩
    else if e.1 = k + 1 then ⟨k, by omega⟩
    else if e.1 = k + 2 then ⟨k + 1, by omega⟩
    else ⟨k + 2, by omega⟩
  a e :=
    if e.1 < k then true
    else if e.1 = k then true
    else if e.1 = k + 1 then false
    else if e.1 = k + 2 then false
    else true
  b e :=
    if e.1 < k then true
    else if e.1 = k then true
    else if e.1 = k + 1 then true
    else false
  clk e :=
    if e.1 = k + 1 ∨ e.1 = k + 2 then true else false
  ν v := decide (v.1 = k + 1)

private theorem delayDetector_val_chain (k : ℕ) (W : Bool → Clock) :
    ∀ (i : ℕ) (hi : i ≤ k) (m : ℕ),
      (delayDetectorMSys k).val W m ⟨i, by omega⟩ = decide (i ≤ ticks (W false) m) := by
  intro i
  induction i with
  | zero =>
    intro _ m
    rw [MSys.val_eq]
    have hno : ∀ e : Fin (k + 4), (delayDetectorMSys k).src e ≠ ⟨0, by omega⟩ := by
      intro e he
      have h0 : ((delayDetectorMSys k).src e).1 = 0 := congrArg Fin.val he
      simp only [delayDetectorMSys] at h0
      split_ifs at h0
    have hν : (delayDetectorMSys k).ν ⟨0, by omega⟩ = false := by simp [delayDetectorMSys]
    rw [hν, Bool.false_xor, decide_eq_true (Nat.zero_le _)]
    simp only [decide_eq_true_eq]
    exact fun e he => absurd he (hno e)
  | succ i ih =>
    intro hi m
    rw [MSys.val_eq]
    have hν : (delayDetectorMSys k).ν ⟨i + 1, by omega⟩ = false := by
      simp [delayDetectorMSys]; omega
    rw [hν, Bool.false_xor, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    let e₀ : Fin (k + 4) := ⟨i, by omega⟩
    have he₀_src : (delayDetectorMSys k).src e₀ = ⟨i + 1, by omega⟩ := by
      ext; simp [delayDetectorMSys, e₀, show i < k by omega]
    have huniq : ∀ e : Fin (k + 4), (delayDetectorMSys k).src e = ⟨i + 1, by omega⟩ → e = e₀ := by
      intro e he
      have hv : ((delayDetectorMSys k).src e).1 = i + 1 := congrArg Fin.val he
      simp only [delayDetectorMSys] at hv
      ext
      change e.1 = i
      split_ifs at hv <;> simp only at hv <;> omega
    have he₀_box : ((delayDetectorMSys k).a e₀ ^^ decide ((delayDetectorMSys k).boxAt W e₀ m)) = true ↔
        ¬ ∀ j < m, W false j = true → ticks (W false) j < i := by
      have ha : (delayDetectorMSys k).a e₀ = true := by
        simp [delayDetectorMSys, e₀, show i < k by omega]
      have hb : (delayDetectorMSys k).b e₀ = true := by
        simp [delayDetectorMSys, e₀, show i < k by omega]
      have hclk : (delayDetectorMSys k).clk e₀ = false := by
        simp only [delayDetectorMSys, e₀]
        split_ifs with h1
        · omega
        · rfl
      have htgt : (delayDetectorMSys k).tgt e₀ = ⟨i, by omega⟩ := by
        ext; simp [delayDetectorMSys, e₀, show i < k by omega]
      rw [ha, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
      unfold MSys.boxAt MSys.lit
      rw [hclk, hb, htgt]
      refine not_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
      rw [ih (by omega) j]
      by_cases h : i ≤ ticks (W false) j
      · simp [h, show ¬ ticks (W false) j < i by omega]
      · simp [h, show ticks (W false) j < i by omega]
    constructor
    · intro hall
      have h1 := (he₀_box).mp (hall e₀ he₀_src)
      push Not at h1
      rcases h1 with ⟨j, hjlt, hWj, hile⟩
      have hlt := ticks_lt_of_lt_tick hjlt hWj
      omega
    · intro hle e he
      rw [huniq e he, he₀_box]
      intro hall
      have hex0 : ∃ t, i + 1 ≤ ticks (W false) t := ⟨m, hle⟩
      let t := Nat.find hex0
      have ht_spec : i + 1 ≤ ticks (W false) t := Nat.find_spec hex0
      have ht_le : t ≤ m := Nat.find_min' hex0 hle
      have ht_pos : 0 < t := by
        by_contra h0
        have heq0 : t = 0 := by omega
        rw [heq0, ticks_zero_eq] at ht_spec
        omega
      let j := t - 1
      have hjt : j + 1 = t := by omega
      have hj_not : ¬ (i + 1 ≤ ticks (W false) j) := Nat.find_min hex0 (by omega)
      have hWj : W false j = true := by
        by_contra hnf
        have hwf : W false j = false := Bool.eq_false_iff.mpr hnf
        have : ticks (W false) t = ticks (W false) j := by
          rw [← hjt, ticks_succ_eq]; simp [hwf]
        rw [this] at ht_spec
        exact hj_not ht_spec
      have hstep : ticks (W false) t = ticks (W false) j + 1 := by
        rw [← hjt, ticks_succ_eq]; simp [hWj]
      have hlt := hall j (by omega) hWj
      omega

private theorem delayDetector_val_p (k : ℕ) (W : Bool → Clock) (m : ℕ) :
    (delayDetectorMSys k).val W m ⟨k + 1, by omega⟩ =
      !((!decide (∀ j < m, W false j = true → ticks (W false) j < k)) &&
        decide (∀ j < m, W true j = true → ticks (W false) j < k)) := by
  rw [MSys.val_eq]
  have hν : (delayDetectorMSys k).ν ⟨k + 1, by omega⟩ = true := by simp [delayDetectorMSys]
  rw [hν, Bool.true_xor]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  let ek : Fin (k + 4) := ⟨k, by omega⟩
  let ek1 : Fin (k + 4) := ⟨k + 1, by omega⟩
  have hek_src : (delayDetectorMSys k).src ek = ⟨k + 1, by omega⟩ := by
    ext; simp [delayDetectorMSys, ek]
  have hek1_src : (delayDetectorMSys k).src ek1 = ⟨k + 1, by omega⟩ := by
    ext; simp [delayDetectorMSys, ek1]
  have hsrc_cases : ∀ e : Fin (k + 4),
      (delayDetectorMSys k).src e = ⟨k + 1, by omega⟩ → e = ek ∨ e = ek1 := by
    intro e he
    have hv : ((delayDetectorMSys k).src e).1 = k + 1 := congrArg Fin.val he
    simp only [delayDetectorMSys] at hv
    split_ifs at hv <;> simp only at hv
    · omega
    · left; ext; change e.1 = k; omega
    · right; ext; change e.1 = k + 1; omega
    · omega
    · omega
  have hek_iff : ((delayDetectorMSys k).a ek ^^ decide ((delayDetectorMSys k).boxAt W ek m)) = true ↔
      ¬ ∀ j < m, W false j = true → ticks (W false) j < k := by
    have ha : (delayDetectorMSys k).a ek = true := by simp [delayDetectorMSys, ek]
    have hb : (delayDetectorMSys k).b ek = true := by simp [delayDetectorMSys, ek]
    have hclk : (delayDetectorMSys k).clk ek = false := by
      simp only [delayDetectorMSys, ek]
      split_ifs with h1
      · omega
      · rfl
    have htgt : (delayDetectorMSys k).tgt ek = ⟨k, by omega⟩ := by
      ext; simp [delayDetectorMSys, ek]
    rw [ha, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
    unfold MSys.boxAt MSys.lit
    rw [hclk, hb, htgt]
    refine not_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
    rw [delayDetector_val_chain k W k le_rfl j]
    by_cases h : k ≤ ticks (W false) j
    · simp [h, show ¬ ticks (W false) j < k by omega]
    · simp [h, show ticks (W false) j < k by omega]
  have hek1_iff : ((delayDetectorMSys k).a ek1 ^^ decide ((delayDetectorMSys k).boxAt W ek1 m)) = true ↔
      ∀ j < m, W true j = true → ticks (W false) j < k := by
    have ha : (delayDetectorMSys k).a ek1 = false := by simp [delayDetectorMSys, ek1]
    have hb : (delayDetectorMSys k).b ek1 = true := by simp [delayDetectorMSys, ek1]
    have hclk : (delayDetectorMSys k).clk ek1 = true := by simp [delayDetectorMSys, ek1]
    have htgt : (delayDetectorMSys k).tgt ek1 = ⟨k, by omega⟩ := by
      ext; simp [delayDetectorMSys, ek1]
    rw [ha, Bool.false_xor, decide_eq_true_eq]
    unfold MSys.boxAt MSys.lit
    rw [hclk, hb, htgt]
    refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [delayDetector_val_chain k W k le_rfl j]
    by_cases h : k ≤ ticks (W false) j
    · simp [h, show ¬ ticks (W false) j < k by omega]
    · simp [h, show ticks (W false) j < k by omega]
  constructor
  · intro hall
    exact ⟨hek_iff.mp (hall ek hek_src), hek1_iff.mp (hall ek1 hek1_src)⟩
  · rintro ⟨h0, h1⟩ e he
    rcases hsrc_cases e he with rfl | rfl
    · exact hek_iff.mpr h0
    · exact hek1_iff.mpr h1

private theorem delayDetector_val_q (k : ℕ) (W : Bool → Clock) (m : ℕ) :
    (delayDetectorMSys k).val W m ⟨k + 2, by omega⟩ =
      decide (∀ j < m, W true j = true → (delayDetectorMSys k).val W j ⟨k + 1, by omega⟩ = true) := by
  rw [MSys.val_eq]
  have hν : (delayDetectorMSys k).ν ⟨k + 2, by omega⟩ = false := by simp [delayDetectorMSys]
  rw [hν, Bool.false_xor, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  let ek2 : Fin (k + 4) := ⟨k + 2, by omega⟩
  have hek2_src : (delayDetectorMSys k).src ek2 = ⟨k + 2, by omega⟩ := by
    ext; simp [delayDetectorMSys, ek2]
  have huniq : ∀ e : Fin (k + 4), (delayDetectorMSys k).src e = ⟨k + 2, by omega⟩ → e = ek2 := by
    intro e he
    have hv : ((delayDetectorMSys k).src e).1 = k + 2 := congrArg Fin.val he
    simp only [delayDetectorMSys] at hv
    ext
    change e.1 = k + 2
    split_ifs at hv <;> simp only at hv <;> omega
  have hek2_iff : ((delayDetectorMSys k).a ek2 ^^ decide ((delayDetectorMSys k).boxAt W ek2 m)) = true ↔
      ∀ j < m, W true j = true → (delayDetectorMSys k).val W j ⟨k + 1, by omega⟩ = true := by
    have ha : (delayDetectorMSys k).a ek2 = false := by simp [delayDetectorMSys, ek2]
    have hb : (delayDetectorMSys k).b ek2 = false := by simp [delayDetectorMSys, ek2]
    have hclk : (delayDetectorMSys k).clk ek2 = true := by simp [delayDetectorMSys, ek2]
    have htgt : (delayDetectorMSys k).tgt ek2 = ⟨k + 1, by omega⟩ := by
      ext; simp [delayDetectorMSys, ek2]
    rw [ha, Bool.false_xor, decide_eq_true_eq]
    unfold MSys.boxAt MSys.lit
    rw [hclk, hb, htgt]
    simp
  constructor
  · intro hall; exact hek2_iff.mp (hall ek2 hek2_src)
  · intro hok e he; rw [huniq e he]; exact hek2_iff.mpr hok

private theorem delayDetector_val_h (k : ℕ) (W : Bool → Clock) (m : ℕ) :
    (delayDetectorMSys k).val W m ⟨k + 3, by omega⟩ =
      !decide (∀ j < m, W false j = true → (delayDetectorMSys k).val W j ⟨k + 2, by omega⟩ = true) := by
  rw [MSys.val_eq]
  have hν : (delayDetectorMSys k).ν ⟨k + 3, by omega⟩ = false := by simp [delayDetectorMSys]
  rw [hν, Bool.false_xor, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  let ek3 : Fin (k + 4) := ⟨k + 3, by omega⟩
  have hek3_src : (delayDetectorMSys k).src ek3 = ⟨k + 3, by omega⟩ := by
    ext; simp [delayDetectorMSys, ek3]
  have huniq : ∀ e : Fin (k + 4), (delayDetectorMSys k).src e = ⟨k + 3, by omega⟩ → e = ek3 := by
    intro e he
    have hv : ((delayDetectorMSys k).src e).1 = k + 3 := congrArg Fin.val he
    simp only [delayDetectorMSys] at hv
    ext
    change e.1 = k + 3
    have he_lt := e.2
    split_ifs at hv <;> simp only at hv <;> omega
  have hek3_iff : ((delayDetectorMSys k).a ek3 ^^ decide ((delayDetectorMSys k).boxAt W ek3 m)) = true ↔
      ¬ ∀ j < m, W false j = true → (delayDetectorMSys k).val W j ⟨k + 2, by omega⟩ = true := by
    have ha : (delayDetectorMSys k).a ek3 = true := by simp [delayDetectorMSys, ek3]
    have hb : (delayDetectorMSys k).b ek3 = false := by simp [delayDetectorMSys, ek3]
    have hclk : (delayDetectorMSys k).clk ek3 = false := by
      simp only [delayDetectorMSys, ek3]
      split_ifs with h1
      · omega
      · rfl
    have htgt : (delayDetectorMSys k).tgt ek3 = ⟨k + 2, by omega⟩ := by
      ext; simp [delayDetectorMSys, ek3]
    rw [ha, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
    unfold MSys.boxAt MSys.lit
    rw [hclk, hb, htgt]
    simp
  constructor
  · intro hall; exact hek3_iff.mp (hall ek3 hek3_src)
  · intro hok e he; rw [huniq e he]; exact hek3_iff.mpr hok

private theorem delayDetector_witness {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁)
    {m₀ : ℕ} (hagree : ∀ m < m₀, W₀ m = W₁ m) (hW₀ : W₀ m₀ = true) (hW₁ : W₁ m₀ = false) :
    let k := ticks W₀ m₀
    let S := delayDetectorMSys k
    S.limit (pairClock W₀ W₁) ⟨k + 2, by omega⟩ ≠ S.limit (fun _ => W₀) ⟨k + 2, by omega⟩ ∧
    (S.IsHole (pairClock W₀ W₁) W₀ ⟨k + 3, by omega⟩ ↔
      ¬ S.IsHole (fun _ => W₀) W₀ ⟨k + 3, by omega⟩) ∧
    (S.IsHole (pairClock W₀ W₁) W₁ ⟨k + 3, by omega⟩ ↔
      ¬ S.IsHole (fun _ => W₀) W₀ ⟨k + 3, by omega⟩) := by
  classical
  intro k S
  have hsync_p : ∀ m, (delayDetectorMSys k).val (fun _ => W₀) m ⟨k + 1, by omega⟩ = true := by
    intro m
    rw [delayDetector_val_p]
    cases decide (∀ j < m, W₀ j = true → ticks W₀ j < k) <;> rfl
  have hsync_q : ∀ m, (delayDetectorMSys k).val (fun _ => W₀) m ⟨k + 2, by omega⟩ = true := by
    intro m
    rw [delayDetector_val_q]
    exact decide_eq_true fun j _ _ => hsync_p j
  have hsync_h : ∀ m, (delayDetectorMSys k).val (fun _ => W₀) m ⟨k + 3, by omega⟩ = false := by
    intro m
    rw [delayDetector_val_h]
    rw [decide_eq_true fun j _ _ => hsync_q j]
    rfl
  have hsync_lim_q : S.limit (fun _ => W₀) ⟨k + 2, by omega⟩ = true := by
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (fun _ => W₀) ⟨k + 2, by omega⟩
    rw [← hN N le_rfl]
    exact hsync_q N
  have hsync_not_hole_h : ¬ S.IsHole (fun _ => W₀) W₀ ⟨k + 3, by omega⟩ := by
    intro hh
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (fun _ => W₀) ⟨k + 3, by omega⟩
    have hlim : S.limit (fun _ => W₀) ⟨k + 3, by omega⟩ = false := by
      rw [← hN N le_rfl]
      exact hsync_h N
    have h1 := hh.1
    rw [hlim] at h1
    exact Bool.false_ne_true h1
  have hm₁_ex : ∃ m, m₀ < m ∧ W₁ m = true := exists_tick_gt h₁ m₀
  let m₁ := Nat.find hm₁_ex
  have hm₁_gt : m₀ < m₁ := (Nat.find_spec hm₁_ex).1
  have hm₁_tick : W₁ m₁ = true := (Nat.find_spec hm₁_ex).2
  have hm₁_min : ∀ m, m₀ < m → m < m₁ → W₁ m = false := fun m hm0 hm1 =>
    Bool.eq_false_iff.mpr fun h => Nat.find_min hm₁_ex hm1 ⟨hm0, h⟩
  have hp_m₁ : (delayDetectorMSys k).val (pairClock W₀ W₁) m₁ ⟨k + 1, by omega⟩ = false := by
    rw [delayDetector_val_p]
    have h0_dead : ¬ ∀ j < m₁, W₀ j = true → ticks W₀ j < k := by
      intro hall
      have := hall m₀ hm₁_gt hW₀
      omega
    have h1_alive : ∀ j < m₁, W₁ j = true → ticks W₀ j < k := by
      intro j hj hW₁j
      by_cases hjlt : j < m₀
      · have hW₀j : W₀ j = true := by rw [hagree j hjlt]; exact hW₁j
        exact ticks_lt_of_lt_tick hjlt hW₀j
      · by_cases hjeq : j = m₀
        · subst hjeq; rw [hW₁] at hW₁j; exact absurd hW₁j Bool.false_ne_true
        · have hf := hm₁_min j (by omega) hj
          rw [hf] at hW₁j; exact absurd hW₁j Bool.false_ne_true
    rw [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ⟨h0_dead, h1_alive⟩
  have hq_after : ∀ m, m₁ < m → (delayDetectorMSys k).val (pairClock W₀ W₁) m ⟨k + 2, by omega⟩ = false := by
    intro m hm
    rw [delayDetector_val_q]
    refine decide_eq_false fun hall => ?_
    have := hall m₁ hm hm₁_tick
    rw [hp_m₁] at this
    exact Bool.false_ne_true this
  have hq_lim : S.limit (pairClock W₀ W₁) ⟨k + 2, by omega⟩ = false := by
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (pairClock W₀ W₁) ⟨k + 2, by omega⟩
    let M := max N (m₁ + 1)
    rw [← hN M (le_max_left _ _)]
    exact hq_after M (by omega)
  have hm₂_ex : ∃ m, m₁ < m ∧ W₀ m = true := exists_tick_gt h₀ m₁
  let m₂ := Nat.find hm₂_ex
  have hm₂_gt : m₁ < m₂ := (Nat.find_spec hm₂_ex).1
  have hm₂_tick : W₀ m₂ = true := (Nat.find_spec hm₂_ex).2
  have hm₂_min : ∀ m, m₁ < m → m < m₂ → W₀ m = false := fun m hm1 hm2 =>
    Bool.eq_false_iff.mpr fun h => Nat.find_min hm₂_ex hm2 ⟨hm1, h⟩
  have hq_le_m₁ : ∀ j ≤ m₁, (delayDetectorMSys k).val (pairClock W₀ W₁) j ⟨k + 2, by omega⟩ = true := by
    intro j hj
    rw [delayDetector_val_q]
    refine decide_eq_true fun r hr hW₁r => ?_
    rw [delayDetector_val_p]
    have hr_lt_m₀ : r < m₀ := by
      dsimp only [pairClock] at hW₁r
      by_contra hge
      by_cases hreq : r = m₀
      · subst hreq; rw [hW₁] at hW₁r; exact absurd hW₁r Bool.false_ne_true
      · have hf := hm₁_min r (by omega) (by omega)
        rw [hf] at hW₁r; exact absurd hW₁r Bool.false_ne_true
    have h0_alive : ∀ s < r, W₀ s = true → ticks W₀ s < k := fun s hs hW₀s =>
      ticks_lt_of_lt_tick (lt_trans hs hr_lt_m₀) hW₀s
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    exact Or.inl h0_alive
  have hh_m₁ : (delayDetectorMSys k).val (pairClock W₀ W₁) m₁ ⟨k + 3, by omega⟩ = false := by
    rw [delayDetector_val_h]
    rw [Bool.not_eq_false', decide_eq_true_eq]
    exact fun j hj _ => hq_le_m₁ j (by omega)
  have hh_m₂ : (delayDetectorMSys k).val (pairClock W₀ W₁) m₂ ⟨k + 3, by omega⟩ = false := by
    rw [delayDetector_val_h]
    rw [Bool.not_eq_false', decide_eq_true_eq]
    intro j hj hW₀j
    dsimp only [pairClock] at hW₀j
    have hjle : j ≤ m₁ := by
      by_contra hgt
      have hf := hm₂_min j (by omega) hj
      rw [hf] at hW₀j
      exact Bool.false_ne_true hW₀j
    exact hq_le_m₁ j hjle
  have hh_after : ∀ m, m₂ < m → (delayDetectorMSys k).val (pairClock W₀ W₁) m ⟨k + 3, by omega⟩ = true := by
    intro m hm
    rw [delayDetector_val_h]
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hall
    have := hall m₂ hm hm₂_tick
    rw [hq_after m₂ hm₂_gt] at this
    exact Bool.false_ne_true this
  have hh_lim : S.limit (pairClock W₀ W₁) ⟨k + 3, by omega⟩ = true := by
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (pairClock W₀ W₁) ⟨k + 3, by omega⟩
    let M := max N (m₂ + 1)
    rw [← hN M (le_max_left _ _)]
    exact hh_after M (by omega)
  have hhole_W₀ : S.IsHole (pairClock W₀ W₁) W₀ ⟨k + 3, by omega⟩ := by
    refine ⟨hh_lim, fun hprov => ?_⟩
    have := hprov m₂ hm₂_tick
    change (delayDetectorMSys k).val (pairClock W₀ W₁) m₂ ⟨k + 3, by omega⟩ = true at this
    rw [hh_m₂] at this
    exact Bool.false_ne_true this
  have hhole_W₁ : S.IsHole (pairClock W₀ W₁) W₁ ⟨k + 3, by omega⟩ := by
    refine ⟨hh_lim, fun hprov => ?_⟩
    have := hprov m₁ hm₁_tick
    change (delayDetectorMSys k).val (pairClock W₀ W₁) m₁ ⟨k + 3, by omega⟩ = true at this
    rw [hh_m₁] at this
    exact Bool.false_ne_true this
  refine ⟨by rw [hq_lim, hsync_lim_q]; decide, ?_, ?_⟩
  · simp [hhole_W₀, hsync_not_hole_h]
  · simp [hhole_W₁, hsync_not_hole_h]

/-! ### `(k + 1)`-Vertex `MGSys` Exceeding `|V| + 1` for Every `W₀ ≠ W₁` -/

/-- `(k + 1)`-vertex bimodal `MGSys` achieving `k + 3 > (k + 1) + 1` active
state changes whenever `W₀` and `W₁` first disagree at `m₀` with
`ticks W₀ m₀ = k`, `W₀ m₀ = true`, `W₁ m₀ = false`. -/
def desyncMGSys (k : ℕ) : MGSys (Fin (k + 1)) Bool where
  f v boxes :=
    match k with
    | 0 =>
      if boxes ⟨0, Nat.zero_lt_succ 0⟩ false false then false
      else if boxes ⟨0, Nat.zero_lt_succ 0⟩ false true &&
              boxes ⟨0, Nat.zero_lt_succ 0⟩ true true then true
      else if boxes ⟨0, Nat.zero_lt_succ 0⟩ true false then false
      else true
    | k' + 1 =>
      let last : Fin (k' + 2) := ⟨k' + 1, Nat.lt_succ_self _⟩
      let pen : Fin (k' + 2) := ⟨k', by omega⟩
      if boxes ⟨0, Nat.zero_lt_succ _⟩ false false then
        false
      else
        match firstFin (k' + 1) (fun i => boxes ⟨i.1, by omega⟩ false true) with
        | some i => decide (v.1 = i.1)
        | none =>
          if boxes last false true && boxes last true true then
            decide (v = last)
          else if boxes pen true true then
            decide (v = pen)
          else
            false

private theorem desyncMGSys_zero_f (boxes : Fin 1 → Bool → Bool → Bool) :
    (desyncMGSys 0).f 0 boxes =
      if boxes 0 false false then false
      else if boxes 0 false true && boxes 0 true true then true
      else if boxes 0 true false then false
      else true := rfl

private theorem desyncMGSys_succ_f (k' : ℕ) (v : Fin (k' + 2))
    (boxes : Fin (k' + 2) → Bool → Bool → Bool) :
    (desyncMGSys (k' + 1)).f v boxes =
      if boxes 0 false false then false
      else
        match firstFin (k' + 1) (fun i => boxes ⟨i.1, by omega⟩ false true) with
        | some i => decide (v.1 = i.1)
        | none =>
          if boxes ⟨k' + 1, Nat.lt_succ_self _⟩ false true &&
             boxes ⟨k' + 1, Nat.lt_succ_self _⟩ true true then
            decide (v = ⟨k' + 1, Nat.lt_succ_self _⟩)
          else if boxes ⟨k', by omega⟩ true true then
            decide (v = ⟨k', by omega⟩)
          else false := rfl

private theorem firstFin_none_aux :
    ∀ {n : ℕ} {p : Fin n → Bool}, (∀ i, p i = false) → firstFin n p = none
  | 0, _, _ => rfl
  | n + 1, p, h => by
    simp only [firstFin, h 0, Bool.false_eq_true, ↓reduceIte]
    rw [firstFin_none_aux fun r => h r.succ]
    rfl

private theorem firstFin_some_aux :
    ∀ {n : ℕ} {p : Fin n → Bool} {i : Fin n},
      (∀ r : Fin n, r.1 < i.1 → p r = false) → p i = true → firstFin n p = some i
  | 0, _, i, _, _ => i.elim0
  | n + 1, p, i, hlo, hhi => by
    cases i using Fin.cases with
    | zero => simp [firstFin, hhi]
    | succ i' =>
      have hp0 : p 0 = false := hlo 0 (Nat.zero_lt_succ _)
      simp only [firstFin, hp0, Bool.false_eq_true, ↓reduceIte]
      rw [firstFin_some_aux (fun r hr => hlo r.succ (Nat.succ_lt_succ hr)) hhi]
      rfl

private theorem desyncMGSys_zero_beats {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁)
    {m₀ : ℕ} (hagree : ∀ m < m₀, W₀ m = W₁ m) (hW₀ : W₀ m₀ = true) (hW₁ : W₁ m₀ = false)
    (hk0 : ticks W₀ m₀ = 0) :
    ∃ N : ℕ, (desyncMGSys 0).activeChanges (pairClock W₀ W₁) N > 2 := by
  classical
  let G := desyncMGSys 0
  let W := pairClock W₀ W₁
  have hbefore_W₀ : ∀ m < m₀, W₀ m = false := by
    intro m hm
    by_contra hnt
    have hwt : W₀ m = true := Bool.eq_true_of_not_eq_false (by simpa using hnt)
    have hlt := ticks_lt_of_lt_tick hm hwt
    omega
  have hbefore_W₁ : ∀ m < m₀, W₁ m = false := fun m hm => by
    rw [← hagree m hm]; exact hbefore_W₀ m hm
  have hboxes_le : ∀ m ≤ m₀, ∀ c b, G.boxesAt W m 0 c b = true := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ j ih =>
      intro hj c b
      have hprev := ih (by omega)
      have hj0 : W₀ j = false := hbefore_W₀ j (by omega)
      have hj1 : W₁ j = false := hbefore_W₁ j (by omega)
      have hWj : W c j = false := by cases c <;> simp [W, pairClock, hj0, hj1]
      simp [MGSys.boxesAt, hprev c b, hWj]
  have hval_m₀ : G.val W m₀ 0 = false := by
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hboxes_le m₀ le_rfl false false]
    rfl
  have hboxes_succ :
      G.boxesAt W (m₀ + 1) 0 false false = false ∧
      G.boxesAt W (m₀ + 1) 0 false true = true ∧
      G.boxesAt W (m₀ + 1) 0 true false = true ∧
      G.boxesAt W (m₀ + 1) 0 true true = true := by
    have h0 := hboxes_le m₀ le_rfl
    have hfm : G.f 0 (G.boxesAt W m₀) = false := hval_m₀
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [MGSys.boxesAt, h0, hfm, W, pairClock, hW₀, hW₁]
  have hval_succ : G.val W (m₀ + 1) 0 = true := by
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hboxes_succ.1, hboxes_succ.2.1, hboxes_succ.2.2.2]
    rfl
  have hma_ex : ∃ m, m₀ < m ∧ (W₀ m = true ∨ W₁ m = true) := by
    obtain ⟨m, hm, hW⟩ := exists_tick_gt h₀ m₀
    exact ⟨m, hm, Or.inl hW⟩
  let m_a := Nat.find hma_ex
  have hma_gt : m₀ < m_a := (Nat.find_spec hma_ex).1
  have hma_tick : W₀ m_a = true ∨ W₁ m_a = true := (Nat.find_spec hma_ex).2
  have hma_min : ∀ m, m₀ < m → m < m_a → W₀ m = false ∧ W₁ m = false := by
    intro m hm1 hm2
    have hnot := Nat.find_min hma_ex hm2
    constructor <;>
      (by_contra h; exact hnot ⟨hm1, by
        have ht : _ = true := Bool.eq_true_of_not_eq_false (by simpa using h)
        first | exact Or.inl ht | exact Or.inr ht⟩)
  have hboxes_ma : ∀ m, m₀ + 1 ≤ m → m ≤ m_a →
      G.boxesAt W m 0 false false = false ∧
      G.boxesAt W m 0 false true = true ∧
      G.boxesAt W m 0 true false = true ∧
      G.boxesAt W m 0 true true = true := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact hboxes_succ
    | succ j hj1 ih =>
      intro hj2
      have hprev := ih (by omega)
      have ⟨h0f, h1f⟩ := hma_min j (by omega) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [MGSys.boxesAt, hprev, W, pairClock, h0f, h1f]
  have hval_ma : G.val W m_a 0 = true := by
    have hb := hboxes_ma m_a (by omega) le_rfl
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hb.1, hb.2.1, hb.2.2.2]
    rfl
  have hboxes_ma1 :
      G.boxesAt W (m_a + 1) 0 false false = false ∧
      (G.boxesAt W (m_a + 1) 0 false true && G.boxesAt W (m_a + 1) 0 true true) = false ∧
      G.boxesAt W (m_a + 1) 0 true false = true := by
    have hb := hboxes_ma m_a (by omega) le_rfl
    have hfm : G.f 0 (G.boxesAt W m_a) = true := hval_ma
    refine ⟨by simp [MGSys.boxesAt, hb.1], ?_, ?_⟩
    · rcases hma_tick with h0t | h1t
      · have : G.boxesAt W (m_a + 1) 0 false true = false := by
          simp [MGSys.boxesAt, hb.2.1, hfm, W, pairClock, h0t]
        simp [this]
      · have : G.boxesAt W (m_a + 1) 0 true true = false := by
          simp [MGSys.boxesAt, hb.2.2.2, hfm, W, pairClock, h1t]
        simp [this]
    · cases h1 : W₁ m_a <;> simp [MGSys.boxesAt, hb.2.2.1, hfm, W, pairClock, h1]
  have hval_ma1 : G.val W (m_a + 1) 0 = false := by
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hboxes_ma1.1, hboxes_ma1.2.1, hboxes_ma1.2.2]
    rfl
  have hmb_ex : ∃ m, m_a < m ∧ W₁ m = true := exists_tick_gt h₁ m_a
  let m_b := Nat.find hmb_ex
  have hmb_gt : m_a < m_b := (Nat.find_spec hmb_ex).1
  have hmb_tick : W₁ m_b = true := (Nat.find_spec hmb_ex).2
  have hmb_min : ∀ m, m_a < m → m < m_b → W₁ m = false := fun m hm1 hm2 =>
    Bool.eq_false_iff.mpr fun h => Nat.find_min hmb_ex hm2 ⟨hm1, h⟩
  have hboxes_mb : ∀ m, m_a + 1 ≤ m → m ≤ m_b →
      G.boxesAt W m 0 false false = false ∧
      (G.boxesAt W m 0 false true && G.boxesAt W m 0 true true) = false ∧
      G.boxesAt W m 0 true false = true := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact hboxes_ma1
    | succ j hj1 ih =>
      intro hj2
      have hprev := ih (by omega)
      have h1f : W₁ j = false := hmb_min j (by omega) (by omega)
      refine ⟨by simp [MGSys.boxesAt, hprev.1], ?_,
        by simp [MGSys.boxesAt, hprev.2.2, W, pairClock, h1f]⟩
      rcases Bool.and_eq_false_iff.mp hprev.2.1 with hft | htt
      · simp [MGSys.boxesAt, hft]
      · simp [MGSys.boxesAt, htt]
  have hval_mb : G.val W m_b 0 = false := by
    have hb := hboxes_mb m_b (by omega) le_rfl
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hb.1, hb.2.1, hb.2.2]
    rfl
  have hval_mb1 : G.val W (m_b + 1) 0 = true := by
    have hb := hboxes_mb m_b (by omega) le_rfl
    have hfm : G.f 0 (G.boxesAt W m_b) = false := hval_mb
    have hff : G.boxesAt W (m_b + 1) 0 false false = false := by simp [MGSys.boxesAt, hb.1]
    have h11 : (G.boxesAt W (m_b + 1) 0 false true && G.boxesAt W (m_b + 1) 0 true true) = false := by
      rcases Bool.and_eq_false_iff.mp hb.2.1 with hft | htt
      · simp [MGSys.boxesAt, hft]
      · simp [MGSys.boxesAt, htt]
    have htf : G.boxesAt W (m_b + 1) 0 true false = false := by
      simp [MGSys.boxesAt, hb.2.2, hfm, W, pairClock, hmb_tick]
    unfold MGSys.val
    rw [desyncMGSys_zero_f, hff, h11, htf]
    rfl
  refine ⟨m_b + 1, ?_⟩
  unfold MGSys.activeChanges
  have hsub : ({m₀, m_a, m_b} : Finset ℕ) ⊆
      (Finset.range (m_b + 1)).filter fun m => ∃ v : Fin 1, G.val W (m + 1) v ≠ G.val W m v := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hm with rfl | rfl | rfl
    · exact ⟨by omega, 0, by rw [hval_succ, hval_m₀]; decide⟩
    · exact ⟨by omega, 0, by rw [hval_ma1, hval_ma]; decide⟩
    · exact ⟨by omega, 0, by rw [hval_mb1, hval_mb]; decide⟩
  have hcard3 : ({m₀, m_a, m_b} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  have hle := Finset.card_le_card hsub
  rw [hcard3] at hle
  refine lt_of_lt_of_le (show 2 < 3 by omega) ?_
  convert hle

private theorem desyncMGSys_succ_beats (k' : ℕ) {W₀ W₁ : Clock}
    (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁)
    {m₀ : ℕ} (hagree : ∀ m < m₀, W₀ m = W₁ m) (hW₀ : W₀ m₀ = true) (hW₁ : W₁ m₀ = false)
    (hk : ticks W₀ m₀ = k' + 1) :
    ∃ N : ℕ, (desyncMGSys (k' + 1)).activeChanges (pairClock W₀ W₁) N > (k' + 2) + 1 := by
  classical
  let G := desyncMGSys (k' + 1)
  let W := pairClock W₀ W₁
  let last : Fin (k' + 2) := ⟨k' + 1, Nat.lt_succ_self _⟩
  let pen : Fin (k' + 2) := ⟨k', by omega⟩
  have hboxes_le : ∀ m ≤ m₀, ∀ (w : Fin (k' + 2)) (c : Bool) (b : Bool),
      G.boxesAt W m w c b =
        if ticks W₀ m = 0 then true
        else if b = false then false
        else decide (ticks W₀ m - 1 ≤ w.1) := by
    intro m
    induction m with
    | zero =>
      intro _ w c b
      simp [MGSys.boxesAt, ticks_zero_eq]
    | succ j ih =>
      intro hj w c b
      have hprev := ih (by omega)
      have heqW : W₀ j = W₁ j := hagree j (by omega)
      have hWj : W c j = W₀ j := by cases c <;> simp [W, pairClock, heqW]
      by_cases hjf : W₀ j = false
      · have ht : ticks W₀ (j + 1) = ticks W₀ j := by
          rw [ticks_succ_eq]; simp [hjf]
        simp [MGSys.boxesAt, hWj, hjf, ht, hprev w c b]
      · have hjt : W₀ j = true := Bool.eq_true_of_not_eq_false (by simpa using hjf)
        have ht : ticks W₀ (j + 1) = ticks W₀ j + 1 := by rw [ticks_succ_eq]; simp [hjt]
        have htj_lt : ticks W₀ j < k' + 1 := by
          have := ticks_lt_of_lt_tick (show j < m₀ by omega) hjt
          omega
        have hfv : G.f w (G.boxesAt W j) =
            if ticks W₀ j = 0 then false else decide (w.1 = ticks W₀ j - 1) := by
          rw [desyncMGSys_succ_f]
          by_cases ht0 : ticks W₀ j = 0
          · have h00 : G.boxesAt W j 0 false false = true := by rw [hprev]; simp [ht0]
            simp [h00, ht0]
          · have h00 : G.boxesAt W j 0 false false = false := by rw [hprev]; simp [ht0]
            let idx : Fin (k' + 1) := ⟨ticks W₀ j - 1, by omega⟩
            have hfirst : firstFin (k' + 1) (fun i => G.boxesAt W j ⟨i.1, by omega⟩ false true) =
                some idx := by
              apply firstFin_some_aux
              · intro r hr
                rw [hprev]
                simp only [ht0, ↓reduceIte, Bool.true_eq_false, decide_eq_false_iff_not]
                change r.1 < ticks W₀ j - 1 at hr
                omega
              · rw [hprev]; simp [ht0, idx]
            simp [h00, hfirst, ht0, idx]
        simp only [MGSys.boxesAt, hWj, hjt, Bool.not_true, Bool.false_or, hfv, hprev w c b, ht,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases ht0 : ticks W₀ j = 0
        · cases b <;> simp [ht0]
        · cases b
          · simp [ht0]
          · simp only [ht0, ↓reduceIte, Bool.true_eq_false, Bool.bne_true]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              decide_eq_false_iff_not]
            omega
  have hval_le : ∀ m ≤ m₀, ∀ v : Fin (k' + 2),
      G.val W m v = if ticks W₀ m = 0 then false else decide (v.1 = ticks W₀ m - 1) := by
    intro m hm v
    unfold MGSys.val
    rw [desyncMGSys_succ_f]
    by_cases ht0 : ticks W₀ m = 0
    · have h00 : G.boxesAt W m 0 false false = true := by rw [hboxes_le m hm]; simp [ht0]
      simp [h00, ht0]
    · have h00 : G.boxesAt W m 0 false false = false := by rw [hboxes_le m hm]; simp [ht0]
      have htm_le : ticks W₀ m ≤ k' + 1 := by rw [← hk]; exact ticks_le_of_le hm
      let idx : Fin (k' + 1) := ⟨ticks W₀ m - 1, by omega⟩
      have hfirst : firstFin (k' + 1) (fun i => G.boxesAt W m ⟨i.1, by omega⟩ false true) =
          some idx := by
        apply firstFin_some_aux
        · intro r hr
          rw [hboxes_le m hm]
          simp only [ht0, ↓reduceIte, Bool.true_eq_false, decide_eq_false_iff_not]
          change r.1 < ticks W₀ m - 1 at hr
          omega
        · rw [hboxes_le m hm]; simp [ht0, idx]
      simp [h00, hfirst, ht0, idx]
  have hpre_change : ∀ t : Fin (k' + 1),
      ∃ m < m₀, ticks W₀ m = t.1 ∧ ticks W₀ (m + 1) = t.1 + 1 := by
    intro t
    have hex : ∃ n, t.1 + 1 ≤ ticks W₀ n := ⟨m₀, by omega⟩
    let n := Nat.find hex
    have hn_spec : t.1 + 1 ≤ ticks W₀ n := Nat.find_spec hex
    have hn_le : n ≤ m₀ := Nat.find_min' hex (by omega)
    have hn_pos : 0 < n := by
      by_contra h0
      have heq0 : n = 0 := by omega
      rw [heq0, ticks_zero_eq] at hn_spec
      omega
    let m := n - 1
    have hmn : m + 1 = n := by omega
    have hm_not : ¬ (t.1 + 1 ≤ ticks W₀ m) := Nat.find_min hex (by omega)
    have hWm : W₀ m = true := by
      by_contra hnf
      have hwf : W₀ m = false := Bool.eq_false_iff.mpr hnf
      have : ticks W₀ n = ticks W₀ m := by
        rw [← hmn, ticks_succ_eq]; simp [hwf]
      rw [this] at hn_spec; exact hm_not hn_spec
    have hstep : ticks W₀ n = ticks W₀ m + 1 := by rw [← hmn, ticks_succ_eq]; simp [hWm]
    exact ⟨m, by omega, by omega, by rw [hmn]; omega⟩
  have hval_m₀ : ∀ v : Fin (k' + 2), G.val W m₀ v = decide (v.1 = k') := by
    intro v
    rw [hval_le m₀ le_rfl v, hk]
    simp
  have hboxes_m₀1 :
      (∀ w c, G.boxesAt W (m₀ + 1) w c false = false) ∧
      (∀ i : Fin (k' + 1), G.boxesAt W (m₀ + 1) ⟨i.1, by omega⟩ false true = false) ∧
      G.boxesAt W (m₀ + 1) last false true = true ∧
      G.boxesAt W (m₀ + 1) last true true = true ∧
      G.boxesAt W (m₀ + 1) pen true true = true := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w c
      have hp := hboxes_le m₀ le_rfl w c false
      simp [MGSys.boxesAt, hp, hk]
    · intro i
      have hp := hboxes_le m₀ le_rfl ⟨i.1, by omega⟩ false true
      have hfm : G.f ⟨i.1, by omega⟩ (G.boxesAt W m₀) = decide (i.1 = k') := hval_m₀ _
      simp only [MGSys.boxesAt, hp, hk, Nat.succ_ne_zero, ↓reduceIte, Bool.true_eq_false,
        Nat.add_sub_cancel, W, pairClock, hW₀, Bool.not_true, Bool.false_or, hfm, Bool.bne_true]
      by_cases hi : i.1 = k'
      · simp [hi]
      · have : ¬ k' ≤ i.1 := by have := i.2; omega
        simp [this]
    · have hp := hboxes_le m₀ le_rfl last false true
      have hfm : G.f last (G.boxesAt W m₀) = false := by
        rw [show G.f last (G.boxesAt W m₀) = G.val W m₀ last from rfl, hval_m₀]; simp [last]
      simp [MGSys.boxesAt, hp, hk, hfm, W, pairClock, hW₀, last]
    · have hp := hboxes_le m₀ le_rfl last true true
      simp [MGSys.boxesAt, hp, hk, W, pairClock, hW₁, last]
    · have hp := hboxes_le m₀ le_rfl pen true true
      simp [MGSys.boxesAt, hp, hk, W, pairClock, hW₁, pen]
  have hval_m₀1 : ∀ v : Fin (k' + 2), G.val W (m₀ + 1) v = decide (v = last) := by
    intro v
    unfold MGSys.val
    rw [desyncMGSys_succ_f, hboxes_m₀1.1 0 false,
      firstFin_none_aux hboxes_m₀1.2.1, hboxes_m₀1.2.2.1, hboxes_m₀1.2.2.2.1]
    rfl
  have hma_ex : ∃ m, m₀ < m ∧ (W₀ m = true ∨ W₁ m = true) := by
    obtain ⟨m, hm, hW⟩ := exists_tick_gt h₀ m₀
    exact ⟨m, hm, Or.inl hW⟩
  let m_a := Nat.find hma_ex
  have hma_gt : m₀ < m_a := (Nat.find_spec hma_ex).1
  have hma_tick : W₀ m_a = true ∨ W₁ m_a = true := (Nat.find_spec hma_ex).2
  have hma_min : ∀ m, m₀ < m → m < m_a → W₀ m = false ∧ W₁ m = false := by
    intro m hm1 hm2
    have hnot := Nat.find_min hma_ex hm2
    constructor <;>
      (by_contra h; exact hnot ⟨hm1, by
        have ht : _ = true := Bool.eq_true_of_not_eq_false (by simpa using h)
        first | exact Or.inl ht | exact Or.inr ht⟩)
  have hboxes_ma : ∀ m, m₀ + 1 ≤ m → m ≤ m_a →
      (∀ w c, G.boxesAt W m w c false = false) ∧
      (∀ i : Fin (k' + 1), G.boxesAt W m ⟨i.1, by omega⟩ false true = false) ∧
      G.boxesAt W m last false true = true ∧
      G.boxesAt W m last true true = true ∧
      G.boxesAt W m pen true true = true := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact hboxes_m₀1
    | succ j hj1 ih =>
      intro hj2
      have hp := ih (by omega)
      have ⟨h0f, h1f⟩ := hma_min j (by omega) (by omega)
      refine ⟨fun w c => by simp [MGSys.boxesAt, hp.1 w c],
        fun i => by simp [MGSys.boxesAt, hp.2.1 i],
        by simp [MGSys.boxesAt, hp.2.2.1, W, pairClock, h0f],
        by simp [MGSys.boxesAt, hp.2.2.2.1, W, pairClock, h1f],
        by simp [MGSys.boxesAt, hp.2.2.2.2, W, pairClock, h1f]⟩
  have hval_ma : ∀ v : Fin (k' + 2), G.val W m_a v = decide (v = last) := by
    intro v
    have hb := hboxes_ma m_a (by omega) le_rfl
    unfold MGSys.val
    rw [desyncMGSys_succ_f, hb.1 0 false, firstFin_none_aux hb.2.1, hb.2.2.1, hb.2.2.2.1]
    rfl
  have hboxes_ma1 :
      (∀ w c, G.boxesAt W (m_a + 1) w c false = false) ∧
      (∀ i : Fin (k' + 1), G.boxesAt W (m_a + 1) ⟨i.1, by omega⟩ false true = false) ∧
      (G.boxesAt W (m_a + 1) last false true && G.boxesAt W (m_a + 1) last true true) = false ∧
      G.boxesAt W (m_a + 1) pen true true = true := by
    have hb := hboxes_ma m_a (by omega) le_rfl
    have hflast : G.f last (G.boxesAt W m_a) = true := by
      rw [show G.f last (G.boxesAt W m_a) = G.val W m_a last from rfl, hval_ma]; simp
    have hfpen : G.f pen (G.boxesAt W m_a) = false := by
      rw [show G.f pen (G.boxesAt W m_a) = G.val W m_a pen from rfl, hval_ma]
      simp [pen, last, Fin.ext_iff]
    refine ⟨fun w c => by simp [MGSys.boxesAt, hb.1 w c],
      fun i => by simp [MGSys.boxesAt, hb.2.1 i], ?_, ?_⟩
    · rcases hma_tick with h0t | h1t
      · have : G.boxesAt W (m_a + 1) last false true = false := by
          simp [MGSys.boxesAt, hb.2.2.1, hflast, W, pairClock, h0t]
        simp [this]
      · have : G.boxesAt W (m_a + 1) last true true = false := by
          simp [MGSys.boxesAt, hb.2.2.2.1, hflast, W, pairClock, h1t]
        simp [this]
    · cases h1 : W₁ m_a <;> simp [MGSys.boxesAt, hb.2.2.2.2, hfpen, W, pairClock, h1]
  have hval_ma1 : ∀ v : Fin (k' + 2), G.val W (m_a + 1) v = decide (v = pen) := by
    intro v
    unfold MGSys.val
    rw [desyncMGSys_succ_f, hboxes_ma1.1 0 false, firstFin_none_aux hboxes_ma1.2.1,
      hboxes_ma1.2.2.1, hboxes_ma1.2.2.2]
    rfl
  have hmb_ex : ∃ m, m_a < m ∧ W₁ m = true := exists_tick_gt h₁ m_a
  let m_b := Nat.find hmb_ex
  have hmb_gt : m_a < m_b := (Nat.find_spec hmb_ex).1
  have hmb_tick : W₁ m_b = true := (Nat.find_spec hmb_ex).2
  have hmb_min : ∀ m, m_a < m → m < m_b → W₁ m = false := fun m hm1 hm2 =>
    Bool.eq_false_iff.mpr fun h => Nat.find_min hmb_ex hm2 ⟨hm1, h⟩
  have hboxes_mb : ∀ m, m_a + 1 ≤ m → m ≤ m_b →
      (∀ w c, G.boxesAt W m w c false = false) ∧
      (∀ i : Fin (k' + 1), G.boxesAt W m ⟨i.1, by omega⟩ false true = false) ∧
      (G.boxesAt W m last false true && G.boxesAt W m last true true) = false ∧
      G.boxesAt W m pen true true = true := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact hboxes_ma1
    | succ j hj1 ih =>
      intro hj2
      have hp := ih (by omega)
      have h1f : W₁ j = false := hmb_min j (by omega) (by omega)
      refine ⟨fun w c => by simp [MGSys.boxesAt, hp.1 w c],
        fun i => by simp [MGSys.boxesAt, hp.2.1 i], ?_,
        by simp [MGSys.boxesAt, hp.2.2.2, W, pairClock, h1f]⟩
      rcases Bool.and_eq_false_iff.mp hp.2.2.1 with hft | htt
      · simp [MGSys.boxesAt, hft]
      · simp [MGSys.boxesAt, htt]
  have hval_mb : ∀ v : Fin (k' + 2), G.val W m_b v = decide (v = pen) := by
    intro v
    have hb := hboxes_mb m_b (by omega) le_rfl
    unfold MGSys.val
    rw [desyncMGSys_succ_f, hb.1 0 false, firstFin_none_aux hb.2.1, hb.2.2.1, hb.2.2.2]
    rfl
  have hval_mb1 : ∀ v : Fin (k' + 2), G.val W (m_b + 1) v = false := by
    intro v
    have hb := hboxes_mb m_b (by omega) le_rfl
    have hfpen : G.f pen (G.boxesAt W m_b) = true := by
      rw [show G.f pen (G.boxesAt W m_b) = G.val W m_b pen from rfl, hval_mb]; simp
    have h00 : G.boxesAt W (m_b + 1) 0 false false = false := by
      simp [MGSys.boxesAt, hb.1]
    have hfi : ∀ i : Fin (k' + 1), G.boxesAt W (m_b + 1) ⟨i.1, by omega⟩ false true = false :=
      fun i => by simp [MGSys.boxesAt, hb.2.1 i]
    have hll : (G.boxesAt W (m_b + 1) last false true && G.boxesAt W (m_b + 1) last true true) =
        false := by
      rcases Bool.and_eq_false_iff.mp hb.2.2.1 with hft | htt
      · simp [MGSys.boxesAt, hft]
      · simp [MGSys.boxesAt, htt]
    have hpt : G.boxesAt W (m_b + 1) pen true true = false := by
      simp [MGSys.boxesAt, hb.2.2.2, hfpen, W, pairClock, hmb_tick]
    unfold MGSys.val
    rw [desyncMGSys_succ_f, h00, firstFin_none_aux hfi, hll, hpt]
    rfl
  choose preM hpreM_lt hpreM_t hpreM_succ using hpre_change
  let preSet : Finset ℕ := Finset.univ.image preM
  have hpre_inj : Function.Injective preM := by
    intro t₁ t₂ heq
    have h1 := hpreM_t t₁
    have h2 := hpreM_t t₂
    rw [heq] at h1
    exact Fin.ext (by omega)
  have hpre_card : preSet.card = k' + 1 := by
    rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_univ, Fintype.card_fin]
  let postSet : Finset ℕ := {m₀, m_a, m_b}
  have hpost_card : postSet.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  have hdisj : Disjoint preSet postSet := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨t, _, rfl⟩
    have hlt := hpreM_lt t
    simp only [postSet, Finset.mem_insert, Finset.mem_singleton] at hm2
    omega
  refine ⟨m_b + 1, ?_⟩
  unfold MGSys.activeChanges
  have hsub : preSet ∪ postSet ⊆
      (Finset.range (m_b + 1)).filter fun m =>
        ∃ v : Fin (k' + 2), G.val W (m + 1) v ≠ G.val W m v := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      have hlt := hpreM_lt t
      refine ⟨by omega, ⟨t.1, by omega⟩, ?_⟩
      rw [hval_le (preM t + 1) (by omega), hval_le (preM t) (by omega), hpreM_t t, hpreM_succ t]
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · simp [ht0]; omega
    · simp only [postSet, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · refine ⟨by omega, last, ?_⟩
        rw [hval_m₀1 last, hval_m₀ last]
        simp [last]
      · refine ⟨by omega, pen, ?_⟩
        rw [hval_ma1 pen, hval_ma pen]
        simp [pen, last, Fin.ext_iff]
      · refine ⟨by omega, pen, ?_⟩
        rw [hval_mb1 pen, hval_mb pen]
        simp
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hpre_card, hpost_card] at hle
  refine lt_of_lt_of_le (show (k' + 2) + 1 < k' + 1 + 3 by omega) ?_
  convert hle

private theorem desyncMGSys_beats {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁)
    {m₀ : ℕ} (hagree : ∀ m < m₀, W₀ m = W₁ m) (hW₀ : W₀ m₀ = true) (hW₁ : W₁ m₀ = false) :
    ∃ (nv : ℕ) (G : MGSys (Fin nv) Bool) (N : ℕ),
      G.activeChanges (pairClock W₀ W₁) N > nv + 1 := by
  cases hk : ticks W₀ m₀ with
  | zero =>
    obtain ⟨N, hN⟩ := desyncMGSys_zero_beats h₀ h₁ hagree hW₀ hW₁ hk
    exact ⟨1, desyncMGSys 0, N, hN⟩
  | succ k' =>
    obtain ⟨N, hN⟩ := desyncMGSys_succ_beats k' h₀ h₁ hagree hW₀ hW₁ hk
    exact ⟨k' + 2, desyncMGSys (k' + 1), N, hN⟩

/-! ### Crown Theorem 1: Synchronization Dichotomy (`parallaxis_tfae`) -/

/-- **Synchronization Dichotomy (`parallaxis_tfae`).**
For any pair of infinite clocks `(W₀, W₁)`, desynchronization (`W₀ ≠ W₁`) is
equivalent to:
- a limit flip on some bimodal `MSys`,
- a `W₀`-hole shift on some bimodal `MSys`,
- a `W₁`-hole shift on some bimodal `MSys`,
- exceeding the single-clock active-change ceiling `|V| + 1` on some bimodal `MGSys`. -/
theorem parallaxis_tfae {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁) :
    List.TFAE
      [ W₀ ≠ W₁,
        ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
          S.limit (pairClock W₀ W₁) v ≠ S.limit (fun _ => W₀) v,
        ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
          (S.IsHole (pairClock W₀ W₁) W₀ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v),
        ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
          (S.IsHole (pairClock W₀ W₁) W₁ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v),
        ∃ (nv : ℕ) (G : MGSys (Fin nv) Bool) (N : ℕ),
          G.activeChanges (pairClock W₀ W₁) N > nv + 1 ] := by
  classical
  have h1_to_all : W₀ ≠ W₁ →
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        S.limit (pairClock W₀ W₁) v ≠ S.limit (fun _ => W₀) v) ∧
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₀ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v)) ∧
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₁ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v)) ∧
      (∃ (nv : ℕ) (G : MGSys (Fin nv) Bool) (N : ℕ),
        G.activeChanges (pairClock W₀ W₁) N > nv + 1) := by
    intro hne
    have hex : ∃ m, W₀ m ≠ W₁ m := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let m₀ := Nat.find hex
    have hdis : W₀ m₀ ≠ W₁ m₀ := Nat.find_spec hex
    have hagree : ∀ m < m₀, W₀ m = W₁ m := fun m hm => by
      by_contra h
      exact Nat.find_min hex hm h
    cases hW₀ : W₀ m₀
    · have hW₁ : W₁ m₀ = true := by
        cases h1' : W₁ m₀
        · rw [hW₀, h1'] at hdis; exact absurd rfl hdis
        · rfl
      have hagree' : ∀ m < m₀, W₁ m = W₀ m := fun m hm => (hagree m hm).symm
      obtain ⟨hlim, hh1, hh0⟩ := delayDetector_witness h₁ h₀ hagree' hW₁ hW₀
      obtain ⟨nv, G, N, hmg⟩ := desyncMGSys_beats h₁ h₀ hagree' hW₁ hW₀
      let k := ticks W₁ m₀
      let S := swapClocks (delayDetectorMSys k)
      refine ⟨⟨k + 4, k + 4, S, ⟨k + 2, by omega⟩, ?_⟩,
        ⟨k + 4, k + 4, S, ⟨k + 3, by omega⟩, ?_⟩,
        ⟨k + 4, k + 4, S, ⟨k + 3, by omega⟩, ?_⟩,
        ⟨nv, swapClocksMG G, N, ?_⟩⟩
      · rw [swapClocks_limit, ← sync_limit_eq_of_isInfinite S h₀ h₁,
          show S.limit (fun _ => W₁) ⟨k + 2, by omega⟩ =
            (delayDetectorMSys k).limit (fun _ => W₁) ⟨k + 2, by omega⟩ from by
            obtain ⟨N₁, hN₁⟩ := S.eventually_eq_limit_vertex (fun _ => W₁) ⟨k + 2, by omega⟩
            obtain ⟨N₂, hN₂⟩ := (delayDetectorMSys k).eventually_eq_limit_vertex (fun _ => W₁)
              ⟨k + 2, by omega⟩
            rw [← hN₁ (max N₁ N₂) (le_max_left _ _), ← hN₂ (max N₁ N₂) (le_max_right _ _)]
            exact swapClocks_val_sync (delayDetectorMSys k) W₁ _ _]
        exact hlim
      · rw [swapClocks_isHole, ← sync_isHole_iff_of_isInfinite S h₀ h₁]
        have hsync_swap : S.IsHole (fun _ => W₁) W₁ ⟨k + 3, by omega⟩ ↔
            (delayDetectorMSys k).IsHole (fun _ => W₁) W₁ ⟨k + 3, by omega⟩ := by
          have h1' : (fun _ : Bool => W₁) = pairClock W₁ W₁ := by funext c; cases c <;> rfl
          rw [h1']
          exact swapClocks_isHole (delayDetectorMSys k) W₁ W₁ W₁ _
        rw [hsync_swap]
        exact hh0
      · rw [swapClocks_isHole, ← sync_isHole_iff_of_isInfinite S h₀ h₁]
        have hsync_swap : S.IsHole (fun _ => W₁) W₁ ⟨k + 3, by omega⟩ ↔
            (delayDetectorMSys k).IsHole (fun _ => W₁) W₁ ⟨k + 3, by omega⟩ := by
          have h1' : (fun _ : Bool => W₁) = pairClock W₁ W₁ := by funext c; cases c <;> rfl
          rw [h1']
          exact swapClocks_isHole (delayDetectorMSys k) W₁ W₁ W₁ _
        rw [hsync_swap]
        exact hh1
      · rw [swapClocksMG_activeChanges]; exact hmg
    · have hW₁ : W₁ m₀ = false := by
        cases h1' : W₁ m₀
        · rfl
        · rw [hW₀, h1'] at hdis; exact absurd rfl hdis
      obtain ⟨hlim, hh0, hh1⟩ := delayDetector_witness h₀ h₁ hagree hW₀ hW₁
      obtain ⟨nv, G, N, hmg⟩ := desyncMGSys_beats h₀ h₁ hagree hW₀ hW₁
      let k := ticks W₀ m₀
      exact ⟨⟨k + 4, k + 4, delayDetectorMSys k, ⟨k + 2, by omega⟩, hlim⟩,
        ⟨k + 4, k + 4, delayDetectorMSys k, ⟨k + 3, by omega⟩, hh0⟩,
        ⟨k + 4, k + 4, delayDetectorMSys k, ⟨k + 3, by omega⟩, hh1⟩,
        ⟨nv, G, N, hmg⟩⟩
  have heq_sync : W₀ = W₁ → pairClock W₀ W₁ = fun _ => W₀ := by
    rintro rfl; funext c; cases c <;> rfl
  have h12 : (W₀ ≠ W₁) ↔
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        S.limit (pairClock W₀ W₁) v ≠ S.limit (fun _ => W₀) v) :=
    ⟨fun h => (h1_to_all h).1, fun ⟨_, _, _, _, hv⟩ heq => hv (by rw [heq_sync heq])⟩
  have h13 : (W₀ ≠ W₁) ↔
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₀ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v)) :=
    ⟨fun h => (h1_to_all h).2.1, fun ⟨_, _, _, _, hv⟩ heq => by rw [heq_sync heq] at hv; tauto⟩
  have h14 : (W₀ ≠ W₁) ↔
      (∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₁ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v)) :=
    ⟨fun h => (h1_to_all h).2.2.1,
      fun ⟨_, _, _, _, hv⟩ heq => by rw [heq_sync heq, ← heq] at hv; tauto⟩
  have h15 : (W₀ ≠ W₁) ↔
      (∃ (nv : ℕ) (G : MGSys (Fin nv) Bool) (N : ℕ),
        G.activeChanges (pairClock W₀ W₁) N > nv + 1) :=
    ⟨fun h => (h1_to_all h).2.2.2, fun ⟨nv, G, N, hgt⟩ heq => by
      rw [heq_sync heq] at hgt
      have hle := G.card_activeChanges_sync_le W₀ N
      simp at hle
      omega⟩
  have hmem : ∀ P ∈ [W₀ ≠ W₁,
      ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        S.limit (pairClock W₀ W₁) v ≠ S.limit (fun _ => W₀) v,
      ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₀ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v),
      ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool) (v : Fin nv),
        (S.IsHole (pairClock W₀ W₁) W₁ v ↔ ¬ S.IsHole (fun _ => W₀) W₀ v),
      ∃ (nv : ℕ) (G : MGSys (Fin nv) Bool) (N : ℕ),
        G.activeChanges (pairClock W₀ W₁) N > nv + 1],
      (W₀ ≠ W₁) ↔ P := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact h12
    · exact h13
    · exact h14
    · exact h15
  intro x hx y hy
  exact (hmem x hx).symm.trans (hmem y hy)

/-! ### Crown Theorem 2: Exact Characterization of Vacuum Ignition -/

/-- First ticking level of an infinite clock `W`. -/
noncomputable def firstTick (W : Clock) (hW : IsInfinite W) : ℕ := by
  classical
  exact Nat.find (hW 0)

/-- A pair of clocks `(W₀, W₁)` exhibits **Vacuum Ignition** if some bimodal
`MSys` is completely dead (`stabM = 0`) when synchronized on `W₀`, yet ignites
(`stabM > 0`) on `pairClock W₀ W₁`. -/
def HasVacuumIgnition (W₀ W₁ : Clock) : Prop :=
  ∃ (nv ne : ℕ) (S : MSys (Fin nv) (Fin ne) Bool),
    S.stabM (fun _ => W₀) = 0 ∧ 0 < S.stabM (pairClock W₀ W₁)

/-- Direct 2-vertex, 2-edge Vacuum Ignition witness:
`d₀ ↔ ⊤`, `p ↔ ¬(¬Box₀(¬d₀) ∧ Box₁(¬d₀))`. -/
def vacuumIgnitionMSys : MSys (Fin 2) (Fin 2) Bool where
  src _ := 1
  tgt _ := 0
  a e := if e = 0 then true else false
  b _ := true
  clk e := if e = 0 then false else true
  ν v := if v = 0 then false else true

private theorem vacuumIgnition_val0 (W : Bool → Clock) (m : ℕ) :
    vacuumIgnitionMSys.val W m 0 = true := by
  rw [MSys.val_eq]
  have hν : vacuumIgnitionMSys.ν 0 = false := rfl
  rw [hν, Bool.false_xor, decide_eq_true_eq]
  intro _ h
  simp [vacuumIgnitionMSys] at h

private theorem vacuumIgnition_val1 (W : Bool → Clock) (m : ℕ) :
    vacuumIgnitionMSys.val W m 1 =
      !((!decide (∀ j < m, W false j = false)) &&
        decide (∀ j < m, W true j = false)) := by
  rw [MSys.val_eq]
  have hν : vacuumIgnitionMSys.ν 1 = true := rfl
  rw [hν, Bool.true_xor]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  have hbox0 : vacuumIgnitionMSys.boxAt W 0 m ↔ ∀ j < m, W false j = false := by
    unfold MSys.boxAt MSys.lit
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    change (W false j = true → (vacuumIgnitionMSys.val W j 0 ^^ true) = true) ↔ W false j = false
    rw [vacuumIgnition_val0]
    cases W false j <;> simp
  have hbox1 : vacuumIgnitionMSys.boxAt W 1 m ↔ ∀ j < m, W true j = false := by
    unfold MSys.boxAt MSys.lit
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    change (W true j = true → (vacuumIgnitionMSys.val W j 0 ^^ true) = true) ↔ W true j = false
    rw [vacuumIgnition_val0]
    cases W true j <;> simp
  constructor
  · intro hall
    have h0' := hall 0 rfl
    have h1' := hall 1 rfl
    have ha0 : vacuumIgnitionMSys.a 0 = true := rfl
    have ha1 : vacuumIgnitionMSys.a 1 = false := rfl
    rw [ha0, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, hbox0] at h0'
    rw [ha1, Bool.false_xor, decide_eq_true_eq, hbox1] at h1'
    exact ⟨h0', h1'⟩
  · rintro ⟨h0', h1'⟩ e _
    match e with
    | 0 =>
      have ha0 : vacuumIgnitionMSys.a 0 = true := rfl
      rw [ha0, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, hbox0]
      exact h0'
    | 1 =>
      have ha1 : vacuumIgnitionMSys.a 1 = false := rfl
      rw [ha1, Bool.false_xor, decide_eq_true_eq, hbox1]
      exact h1'

/-- **Exact Characterization of Vacuum Ignition (`firstTick W₀ ≠ firstTick W₁`).**
For any pair of infinite clocks `(W₀, W₁)`, a dead-vacuum synchronized system
(`stabM = 0`) can be ignited iff the two clocks disagree on their very first
tick. Once both clocks share their first tick `t₀`, every failing edge of a
`stabM = 0` system dies simultaneously at `t₀`, locking the system permanently
at `val 0` by `MSys.val_const_from`. -/
theorem vacuumIgnition_iff_firstTick_ne {W₀ W₁ : Clock} (h₀ : IsInfinite W₀) (h₁ : IsInfinite W₁) :
    HasVacuumIgnition W₀ W₁ ↔ firstTick W₀ h₀ ≠ firstTick W₁ h₁ := by
  classical
  constructor
  · rintro ⟨nv, ne, S, hsync0, hpos⟩ hft
    let t₀ := firstTick W₀ h₀
    have hW₀_t₀ : W₀ t₀ = true := (Nat.find_spec (h₀ 0)).2
    have hW₁_t₀ : W₁ t₀ = true := by
      have : firstTick W₁ h₁ = t₀ := hft.symm
      rw [← this]
      exact (Nat.find_spec (h₁ 0)).2
    have hbefore_W₀ : ∀ m < t₀, W₀ m = false := fun m hm =>
      Bool.eq_false_iff.mpr fun h => Nat.find_min (h₀ 0) hm ⟨Nat.zero_le m, h⟩
    have hbefore_W₁ : ∀ m < t₀, W₁ m = false := fun m hm => by
      have hm' : m < firstTick W₁ h₁ := by rwa [← hft]
      exact Bool.eq_false_iff.mpr fun h => Nat.find_min (h₁ 0) hm' ⟨Nat.zero_le m, h⟩
    have hconst_sync : ∀ n v, S.val (fun _ => W₀) n v = S.val (fun _ => W₀) 0 v := by
      have hspec := Nat.find_spec (S.eventually_eq_limit (fun _ => W₀))
      change ∀ n, S.stabM (fun _ => W₀) ≤ n → ∀ v, S.val (fun _ => W₀) n v = S.limit (fun _ => W₀) v at hspec
      rw [hsync0] at hspec
      intro n v
      rw [hspec n (Nat.zero_le n) v, hspec 0 le_rfl v]
    have hboxes_le : ∀ m ≤ t₀, ∀ e, S.boxesAt (pairClock W₀ W₁) m e = true ∧
        S.boxesAt (fun _ => W₀) m e = true := by
      intro m
      induction m with
      | zero => intro _ _; exact ⟨rfl, rfl⟩
      | succ j ih =>
        intro hj e
        have hp := ih (by omega) e
        have h0f := hbefore_W₀ j (by omega)
        have h1f := hbefore_W₁ j (by omega)
        have hpair : pairClock W₀ W₁ (S.clk e) j = false := by
          cases S.clk e <;> simp [pairClock, h0f, h1f]
        simp [MSys.boxesAt, hp.1, hp.2, hpair, h0f]
    have hboxes_eq : S.boxesAt (pairClock W₀ W₁) (t₀ + 1) = S.boxesAt (fun _ => W₀) (t₀ + 1) := by
      funext e
      have hp0 : S.boxesAt (pairClock W₀ W₁) t₀ = S.boxesAt (fun _ => W₀) t₀ := by
        funext e'; rw [(hboxes_le t₀ le_rfl e').1, (hboxes_le t₀ le_rfl e').2]
      have hpair : pairClock W₀ W₁ (S.clk e) t₀ = true := by
        cases S.clk e <;> simp [pairClock, hW₀_t₀, hW₁_t₀]
      simp [MSys.boxesAt, hp0, hpair, hW₀_t₀]
    have hval_le : ∀ m ≤ t₀ + 1, ∀ v,
        S.val (pairClock W₀ W₁) m v = S.val (fun _ => W₀) 0 v := by
      intro m hm v
      by_cases hlt : m ≤ t₀
      · have hbeq : S.boxesAt (pairClock W₀ W₁) m = S.boxesAt (fun _ => W₀) 0 := by
          funext e; exact (hboxes_le m hlt e).1
        unfold MSys.val; rw [hbeq]
      · have hm_eq : m = t₀ + 1 := by omega
        subst hm_eq
        unfold MSys.val
        rw [hboxes_eq]
        exact hconst_sync (t₀ + 1) v
    have hcert : ∀ e, ¬ S.boxAt (pairClock W₀ W₁) e (t₀ + 1) ∨
        S.lit (pairClock W₀ W₁) e (t₀ + 1) := by
      intro e
      by_cases hlit0 : (S.val (fun _ => W₀) 0 (S.tgt e) ^^ S.b e) = true
      · right
        unfold MSys.lit
        rw [hval_le (t₀ + 1) le_rfl]
        exact hlit0
      · left
        intro hbox
        have hpair : pairClock W₀ W₁ (S.clk e) t₀ = true := by
          cases S.clk e <;> simp [pairClock, hW₀_t₀, hW₁_t₀]
        have hlit_t₀ := hbox t₀ (Nat.lt_succ_self t₀) hpair
        unfold MSys.lit at hlit_t₀
        rw [hval_le t₀ (by omega)] at hlit_t₀
        exact hlit0 hlit_t₀
    have hstab0 : S.stabM (pairClock W₀ W₁) = 0 :=
      S.stabM_eq_zero_of_cert (pairClock W₀ W₁) (M := t₀ + 1) hcert fun k v => by
        rw [hval_le k.1 (by omega) v, hval_le (t₀ + 1) le_rfl v]
    omega
  · intro hne
    have hwitness : ∀ {A B : Clock} (hA : IsInfinite A) (hB : IsInfinite B),
        firstTick A hA < firstTick B hB →
        vacuumIgnitionMSys.stabM (fun _ => A) = 0 ∧
        0 < vacuumIgnitionMSys.stabM (pairClock A B) := by
      intro A B hA hB hlt
      have hsync_const : ∀ m v, vacuumIgnitionMSys.val (fun _ => A) m v = true := by
        intro m v
        match v with
        | 0 => exact vacuumIgnition_val0 _ m
        | 1 => rw [vacuumIgnition_val1]; cases decide (∀ j < m, A j = false) <;> rfl
      have hsync0 : vacuumIgnitionMSys.stabM (fun _ => A) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Nat.find_min' (vacuumIgnitionMSys.eventually_eq_limit (fun _ => A)) fun n _ v => ?_
        obtain ⟨N, hN⟩ := vacuumIgnitionMSys.eventually_eq_limit_vertex (fun _ => A) v
        rw [← hN N le_rfl, hsync_const n v, hsync_const N v]
      let tA := firstTick A hA
      have hAtA : A tA = true := (Nat.find_spec (hA 0)).2
      have hB_before : ∀ j < tA + 1, B j = false := fun j hj => by
        have hjB : j < firstTick B hB := by omega
        exact Bool.eq_false_iff.mpr fun h => Nat.find_min (hB 0) hjB ⟨Nat.zero_le j, h⟩
      have hval_0 : vacuumIgnitionMSys.val (pairClock A B) 0 1 = true := by
        rw [vacuumIgnition_val1]; simp
      have hval_tA1 : vacuumIgnitionMSys.val (pairClock A B) (tA + 1) 1 = false := by
        rw [vacuumIgnition_val1]
        have hnotA : ¬ ∀ j < tA + 1, A j = false := fun hall => by
          have := hall tA (Nat.lt_succ_self tA)
          rw [hAtA] at this
          exact Bool.false_ne_true this.symm
        rw [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        exact ⟨hnotA, hB_before⟩
      have hpos : 0 < vacuumIgnitionMSys.stabM (pairClock A B) := by
        by_contra h0'
        have hstab0 : vacuumIgnitionMSys.stabM (pairClock A B) = 0 := by omega
        have hspec := Nat.find_spec (vacuumIgnitionMSys.eventually_eq_limit (pairClock A B))
        change ∀ n, vacuumIgnitionMSys.stabM (pairClock A B) ≤ n →
          ∀ v, vacuumIgnitionMSys.val (pairClock A B) n v =
            vacuumIgnitionMSys.limit (pairClock A B) v at hspec
        rw [hstab0] at hspec
        have h1 := hspec 0 le_rfl 1
        have h2 := hspec (tA + 1) (Nat.zero_le _) 1
        rw [hval_0] at h1
        rw [hval_tA1] at h2
        rw [← h1] at h2
        exact Bool.false_ne_true h2
      exact ⟨hsync0, hpos⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hs, hp⟩ := hwitness h₀ h₁ hlt
      exact ⟨2, 2, vacuumIgnitionMSys, hs, hp⟩
    · obtain ⟨_, hp⟩ := hwitness h₁ h₀ hgt
      let S := swapClocks vacuumIgnitionMSys
      have hS_sync : S.stabM (fun _ => W₀) = 0 := by
        have hconst : ∀ m v, S.val (fun _ => W₀) m v = true := by
          intro m v
          rw [swapClocks_val_sync]
          match v with
          | 0 => exact vacuumIgnition_val0 _ m
          | 1 => rw [vacuumIgnition_val1]; cases decide (∀ j < m, W₀ j = false) <;> rfl
        apply Nat.eq_zero_of_le_zero
        refine Nat.find_min' (S.eventually_eq_limit (fun _ => W₀)) fun n _ v => ?_
        obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (fun _ => W₀) v
        rw [← hN N le_rfl, hconst n v, hconst N v]
      have hS_pos : 0 < S.stabM (pairClock W₀ W₁) := by
        have heq_stab : S.stabM (pairClock W₀ W₁) = vacuumIgnitionMSys.stabM (pairClock W₁ W₀) := by
          unfold MSys.stabM
          congr 1
          funext n
          exact propext (forall_congr' fun m => imp_congr_right fun _ => forall_congr' fun v => by
            rw [swapClocks_val, swapClocks_limit])
        rw [heq_stab]
        exact hp
      exact ⟨2, 2, S, hS_sync, hS_pos⟩

/-! ### Crown Theorem 3: Clock-Skew Error-Correction Threshold (`2t + 1` Majority Encoding) -/

/-- Number of clocks in `W : Fin m → Clock` that disagree with `W_ref`. -/
noncomputable def rogueCount {m : ℕ} (W_ref : Clock) (W : Fin m → Clock) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin m => W c ≠ W_ref).card

/-- Number of clocks in `W : Fin m → Clock` permanently frozen to `fun _ => false`. -/
noncomputable def frozenCount {m : ℕ} (W : Fin m → Clock) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin m => W c = fun _ => false).card

/-- Majority-decoded boxed-literal survival bit across `2 * t + 1` clocks. -/
def majBox {V : Type*} (t : ℕ) (boxes : V → Fin (2 * t + 1) → Bool → Bool)
    (w : V) (b : Bool) : Bool :=
  decide (t < (Finset.univ.filter fun c : Fin (2 * t + 1) => boxes w c b = true).card)

/-- `(2 * t + 1)`-clock majority encoding of any single-clock `MGSys V Unit`. -/
def majEncode {V : Type*} (t : ℕ) (G : MGSys V Unit) : MGSys V (Fin (2 * t + 1)) where
  f v boxes := G.f v fun w _ b => majBox t boxes w b

/-- **Clock-Skew Exact Recovery (`≤ t` Rogue Clocks).**
Whenever at most `t` of the `2 * t + 1` clocks disagree with `W_ref` (even if
the rogue clocks are arbitrarily skewed, paused, or finite/frozen),
`majEncode t G` reproduces the exact trace of `G` on `W_ref` at every level `n`
and every vertex `v`. -/
theorem majEncode_exact_recovery {V : Type*} (t : ℕ) (G : MGSys V Unit)
    (W_ref : Clock) (W : Fin (2 * t + 1) → Clock)
    (hrogue : rogueCount W_ref W ≤ t) :
    ∀ (n : ℕ) (v : V), (majEncode t G).val W n v = G.val (fun _ => W_ref) n v := by
  classical
  let good : Finset (Fin (2 * t + 1)) := Finset.univ.filter fun c => W c = W_ref
  let bad : Finset (Fin (2 * t + 1)) := Finset.univ.filter fun c => W c ≠ W_ref
  have hbad_le : bad.card ≤ t := by simpa [rogueCount, bad] using hrogue
  have hgood_card : t + 1 ≤ good.card := by
    have hunion : good ∪ bad = Finset.univ := by
      ext c; simp [good, bad, em]
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      exact hc2 hc1
    have hsum : good.card + bad.card = 2 * t + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hinv : ∀ n : ℕ,
      (∀ c ∈ good, ∀ w b,
        (majEncode t G).boxesAt W n w c b = G.boxesAt (fun _ => W_ref) n w () b) ∧
      (∀ w b, majBox t ((majEncode t G).boxesAt W n) w b = G.boxesAt (fun _ => W_ref) n w () b) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ _ _ => rfl, fun w b => ?_⟩
      unfold majBox
      simp only [MGSys.boxesAt, decide_eq_true_eq, Finset.filter_true, Finset.card_univ,
        Fintype.card_fin]
      omega
    | succ m ih =>
      rcases ih with ⟨ih_good, ih_maj⟩
      have hfm : ∀ w, (majEncode t G).f w ((majEncode t G).boxesAt W m) =
          G.f w (G.boxesAt (fun _ => W_ref) m) := by
        intro w
        change G.f w (fun w' _ b' => majBox t ((majEncode t G).boxesAt W m) w' b') =
          G.f w (G.boxesAt (fun _ => W_ref) m)
        apply congrArg (G.f w)
        funext w' u b
        cases u
        exact ih_maj w' b
      have hgood_next : ∀ c ∈ good, ∀ w b,
          (majEncode t G).boxesAt W (m + 1) w c b = G.boxesAt (fun _ => W_ref) (m + 1) w () b := by
        intro c hc w b
        have hWc : W c = W_ref := (Finset.mem_filter.mp hc).2
        simp only [MGSys.boxesAt, ih_good c hc w b, hWc, hfm w]
      refine ⟨hgood_next, fun w b => ?_⟩
      unfold majBox
      cases href : G.boxesAt (fun _ => W_ref) (m + 1) w () b
      · simp only [decide_eq_false_iff_not, not_lt]
        have hsub : (Finset.univ.filter fun c : Fin (2 * t + 1) =>
            (majEncode t G).boxesAt W (m + 1) w c b = true) ⊆ bad := by
          intro c hc
          rw [Finset.mem_filter] at hc
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ c, fun heq => ?_⟩
          have hc_good : c ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq⟩
          have hcg := hgood_next c hc_good w b
          rw [href] at hcg
          rw [hcg] at hc
          exact Bool.false_ne_true hc.2
        exact le_trans (Finset.card_le_card hsub) hbad_le
      · simp only [decide_eq_true_eq]
        have hsub : good ⊆ Finset.univ.filter fun c : Fin (2 * t + 1) =>
            (majEncode t G).boxesAt W (m + 1) w c b = true := by
          intro c hc
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ c, ?_⟩
          rw [hgood_next c hc w b, href]
        have hle := Finset.card_le_card hsub
        omega
  intro n v
  change G.f v (fun w _ b => majBox t ((majEncode t G).boxesAt W n) w b) =
    G.f v (G.boxesAt (fun _ => W_ref) n)
  apply congrArg (G.f v)
  funext w u b
  cases u
  exact (hinv n).2 w b

/-- **Sharpness at `t + 1` Corrupted Clocks.**
If `t + 1` of the `2 * t + 1` clocks are frozen (`frozenCount W ≥ t + 1`),
`majEncode t G` freezes permanently at frame `0`
(`∀ n v, val W n v = val_ref 0 v`), breaking recovery for every non-constant
single-clock `G`. -/
theorem majEncode_freezes_at_threshold {V : Type*} (t : ℕ) (G : MGSys V Unit)
    (W : Fin (2 * t + 1) → Clock) (hfrozen : t + 1 ≤ frozenCount W) :
    ∀ (n : ℕ) (v : V), (majEncode t G).val W n v = G.val (fun _ => fullClock) 0 v := by
  classical
  let frz : Finset (Fin (2 * t + 1)) := Finset.univ.filter fun c => W c = fun _ => false
  have hfrz_card : t + 1 ≤ frz.card := by simpa [frozenCount, frz] using hfrozen
  have hfrz_boxes : ∀ n c, c ∈ frz → ∀ w b, (majEncode t G).boxesAt W n w c b = true := by
    intro n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro c hc w b
      have hWc : W c = fun _ => false := (Finset.mem_filter.mp hc).2
      simp [MGSys.boxesAt, ih c hc w b, hWc]
  intro n v
  change G.f v (fun w _ b => majBox t ((majEncode t G).boxesAt W n) w b) =
    G.f v (G.boxesAt (fun _ => fullClock) 0)
  apply congrArg (G.f v)
  funext w u b
  cases u
  simp only [MGSys.boxesAt]
  unfold majBox
  simp only [decide_eq_true_eq]
  have hsub : frz ⊆ Finset.univ.filter fun c : Fin (2 * t + 1) =>
      (majEncode t G).boxesAt W n w c b = true := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hfrz_boxes n c hc w b⟩
  have hle := Finset.card_le_card hsub
  omega

end Parallaxis
