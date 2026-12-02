import Parallaxis.Interval
import Descent.Core.Defect

/-!
# 1-Clock Time-Warp, Sound Pacman Rigidity, and the Stabilization Descent Defect

For a single-clock system `S : MSys V E Unit`, changing the provability clock
from `fullClock` (`fun _ => true`) to any clock `W : Clock` acts by Mostowski
collapse:

1. **`MSys.val_timeWarp`**: `S.val1 W n v = S.valBase (ticks W n) v` for every
   clock `W` (infinite or finite), every level `n`, and every vertex `v`.
2. **Sound Pacman Rigidity**: for every infinite clock `W`,
   - `limit_eq_of_isInfinite`: asymptotic limits are unchanged;
   - `provable_iff_of_isInfinite` and `isHole_iff_of_isInfinite`: provability
     and holes are strictly invariant;
   - `stab_eq_add_missing`: when `W` ticks everywhere from `s = stab S fullClock`
     onward and `0 < s`, stabilization delays by exactly `|M_W|` missing levels.
3. **Descent Defect of Sound Axiom Extensions**: on the Boolean lattice
   `Finset (SoundVert S)` of sound base sentences, the integer context field
   `stabField S` satisfies
   - `defect_stabField_eq`: `Descent.defect (stabField S) A B = |M_A ∩ M_B| - |M_{A ∩ B}|`,
   - `defect_stabField_nonneg`: `0 ≤ Descent.defect (stabField S) A B`.
4. **Finite-Clock Freeze Law**: when `W` stops ticking past `N` with total
   tick count `k = ticks W N`, `S.val1 W n v` freezes permanently at snapshot
   `S.valBase k v`, and holes can differ from base only if `k < s`.
-/

namespace Parallaxis

/-- Constant clock family assigning the same clock `W` to the unique clock index. -/
def constClock (W : Clock) : Unit → Clock := fun _ => W

/-- The full base clock ticking at every level `m : ℕ`. -/
def fullClock : Clock := fun _ => true

/-! ### Mostowski collapse properties of `MSys.ticks` -/

theorem ticks_zero (W : Clock) : MSys.ticks W 0 = 0 := by
  simp [MSys.ticks]

theorem ticks_succ (W : Clock) (n : ℕ) :
    MSys.ticks W (n + 1) = MSys.ticks W n + if W n = true then 1 else 0 := by
  unfold MSys.ticks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · simp

theorem ticks_fullClock (n : ℕ) : MSys.ticks fullClock n = n := by
  simp [MSys.ticks, fullClock]

theorem ticks_mono (W : Clock) {m n : ℕ} (h : m ≤ n) : MSys.ticks W m ≤ MSys.ticks W n := by
  unfold MSys.ticks
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem ticks_lt_of_lt_and_true (W : Clock) {m n : ℕ} (hmn : m < n) (hw : W m = true) :
    MSys.ticks W m < MSys.ticks W n := by
  have h1 : MSys.ticks W (m + 1) = MSys.ticks W m + 1 := by
    rw [ticks_succ]
    simp [hw]
  have h2 : MSys.ticks W (m + 1) ≤ MSys.ticks W n := ticks_mono W hmn
  omega

/-- **Gapless surjectivity (Mostowski collapse).** Every tick count `k < ticks W n`
is achieved at some active level `m < n` with `W m = true`. -/
theorem exists_tick_eq (W : Clock) {n k : ℕ} (hk : k < MSys.ticks W n) :
    ∃ m < n, W m = true ∧ MSys.ticks W m = k := by
  induction n with
  | zero =>
    rw [ticks_zero] at hk
    omega
  | succ n ih =>
    rw [ticks_succ] at hk
    split_ifs at hk with hw
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨m, hm, hwm, htm⟩ := ih hlt
        exact ⟨m, Nat.lt_succ_of_lt hm, hwm, htm⟩
      · exact ⟨n, Nat.lt_succ_self n, hw, rfl⟩
    · obtain ⟨m, hm, hwm, htm⟩ := ih (by omega)
      exact ⟨m, Nat.lt_succ_of_lt hm, hwm, htm⟩

/-- An infinite clock attains arbitrarily large tick counts. -/
theorem exists_ticks_ge_of_isInfinite {W : Clock} (hW : MSys.IsInfinite W) (k : ℕ) :
    ∃ n, k ≤ MSys.ticks W n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hmn, hwm⟩ := hW n
    refine ⟨m + 1, ?_⟩
    have hlt : MSys.ticks W m < MSys.ticks W (m + 1) :=
      ticks_lt_of_lt_and_true W (Nat.lt_add_one m) hwm
    have hle : MSys.ticks W n ≤ MSys.ticks W m := ticks_mono W hmn
    omega

/-- An infinite clock attains every tick count `k` at some active level `m`. -/
theorem exists_active_tick_eq_of_isInfinite {W : Clock} (hW : MSys.IsInfinite W) (k : ℕ) :
    ∃ m, W m = true ∧ MSys.ticks W m = k := by
  obtain ⟨n, hn⟩ := exists_ticks_ge_of_isInfinite hW (k + 1)
  obtain ⟨m, _, hwm, htm⟩ := exists_tick_eq W (by omega : k < MSys.ticks W n)
  exact ⟨m, hwm, htm⟩

/-- For a clock ticking everywhere from `s` onward, `ticks W n = n - |M_W|` for all `n ≥ s`. -/
theorem ticks_eq_sub_missing {W : Clock} {s n : ℕ}
    (hW : ∀ m ≥ s, W m = true) (hsn : s ≤ n) :
    MSys.ticks W n = n - ((Finset.range s).filter fun m => W m = false).card := by
  unfold MSys.ticks
  have hdisj : Disjoint ((Finset.range n).filter fun m => W m = true)
      ((Finset.range n).filter fun m => W m = false) := by
    rw [Finset.disjoint_filter]
    intro m _ ht hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hunion : ((Finset.range n).filter fun m => W m = true) ∪
      ((Finset.range n).filter fun m => W m = false) = Finset.range n := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases W m <;> simp
  have hpart :
      ((Finset.range n).filter fun m => W m = true).card +
      ((Finset.range n).filter fun m => W m = false).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hfilt :
      ((Finset.range n).filter fun m => W m = false) =
      ((Finset.range s).filter fun m => W m = false) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmn, hwf⟩
      refine ⟨?_, hwf⟩
      by_contra hms
      have hwt := hW m (by omega)
      rw [hwt] at hwf
      exact Bool.noConfusion hwf
    · rintro ⟨hms, hwf⟩
      exact ⟨lt_of_lt_of_le hms hsn, hwf⟩
  rw [hfilt] at hpart
  omega

namespace MSys

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Truth value of a single-clock system under clock `W`. -/
def val1 (S : MSys V E Unit) (W : Clock) (n : ℕ) (v : V) : Bool :=
  S.val (constClock W) n v

/-- Base truth value of a single-clock system under `fullClock`. -/
def valBase (S : MSys V E Unit) (n : ℕ) (v : V) : Bool :=
  S.val1 fullClock n v

/-- **Exact Time-Warp Theorem (Mostowski Collapse).** For every single-clock
system `S`, every clock `W` (infinite or finite), every level `n`, and every
vertex `v`, `S.val1 W n v = S.valBase (ticks W n) v`. -/
theorem val_timeWarp (S : MSys V E Unit) (W : Clock) (n : ℕ) (v : V) :
    S.val1 W n v = S.valBase (ticks W n) v := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    unfold valBase val1
    rw [val_eq, val_eq]
    congr 1
    apply decide_eq_decide.mpr
    refine forall₂_congr fun e _ => ?_
    have hbox : S.boxAt (constClock W) e n ↔ S.boxAt (constClock fullClock) e (ticks W n) := by
      unfold boxAt lit constClock
      constructor
      · intro h k hk _
        obtain ⟨m, hmn, hwm, rfl⟩ := exists_tick_eq W hk
        have hstep := h m hmn hwm
        have him : S.val (fun _ => W) m (S.tgt e) = S.val (fun _ => fullClock) (ticks W m) (S.tgt e) :=
          ih m hmn (S.tgt e)
        rw [him] at hstep
        exact hstep
      · intro h m hmn hwm
        have hlt := ticks_lt_of_lt_and_true W hmn hwm
        have hstep := h (ticks W m) hlt rfl
        have him : S.val (fun _ => W) m (S.tgt e) = S.val (fun _ => fullClock) (ticks W m) (S.tgt e) :=
          ih m hmn (S.tgt e)
        rw [him]
        exact hstep
    simp only [decide_eq_decide.mpr hbox]

/-! ### Sound Pacman Rigidity (Infinite Clocks) -/

/-- Under any infinite clock `W`, every vertex has the same asymptotic limit as in base `T`. -/
theorem limit_eq_of_isInfinite (S : MSys V E Unit) {W : Clock} (hW : IsInfinite W) (v : V) :
    S.limit (constClock W) v = S.limit (constClock fullClock) v := by
  obtain ⟨N₁, hN₁⟩ := eventually_eq_limit_vertex S (constClock W) v
  obtain ⟨N₂, hN₂⟩ := eventually_eq_limit_vertex S (constClock fullClock) v
  obtain ⟨N₃, hN₃⟩ := exists_ticks_ge_of_isInfinite hW N₂
  let N := max N₁ N₃
  have h1 : S.val1 W N v = S.limit (constClock W) v := hN₁ N (le_max_left _ _)
  have h2 : S.valBase (ticks W N) v = S.limit (constClock fullClock) v :=
    hN₂ (ticks W N) (le_trans hN₃ (ticks_mono W (le_max_right _ _)))
  rw [← h1, val_timeWarp, h2]

/-- Under any infinite clock `W`, provability of a re-solved sentence is unchanged. -/
theorem provable_iff_of_isInfinite (S : MSys V E Unit) {W : Clock} (hW : IsInfinite W) (v : V) :
    S.Provable (constClock W) W v ↔ S.Provable (constClock fullClock) fullClock v := by
  unfold Provable
  constructor
  · intro h k _
    obtain ⟨m, hwm, htm⟩ := exists_active_tick_eq_of_isInfinite hW k
    have hm := h m hwm
    change S.val1 W m v = true at hm
    rw [val_timeWarp, htm] at hm
    exact hm
  · intro h m _
    change S.val1 W m v = true
    rw [val_timeWarp]
    exact h (ticks W m) rfl

/-- **Pacman Hole Invariance.** No infinite (sound) clock extension can ever
cure or spawn a single hole in a re-solved single-clock system. -/
theorem isHole_iff_of_isInfinite (S : MSys V E Unit) {W : Clock} (hW : IsInfinite W) (v : V) :
    S.IsHole (constClock W) W v ↔ S.IsHole (constClock fullClock) fullClock v := by
  unfold IsHole
  rw [limit_eq_of_isInfinite S hW v, provable_iff_of_isInfinite S hW v]

/-- Exact hole count under clock `W` for a finite vertex set `V`. -/
noncomputable def holeCount [Fintype V] (S : MSys V E Unit) (W : Clock) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V => S.IsHole (constClock W) W v).card

theorem holeCount_eq_of_isInfinite [Fintype V] (S : MSys V E Unit) {W : Clock} (hW : IsInfinite W) :
    S.holeCount W = S.holeCount fullClock := by
  classical
  unfold holeCount
  congr 1
  ext v
  simp [isHole_iff_of_isInfinite S hW v]

/-! ### Exact Stabilization Time and Sound Pacman Delay -/

/-- Exact stabilization level of a single-clock system `S` under clock `W`:
the least `N` from which every vertex permanently equals its limit. -/
noncomputable def stab [Fintype V] (S : MSys V E Unit) (W : Clock) : ℕ := by
  classical
  exact Nat.find (eventually_eq_limit S (constClock W))

theorem stab_spec [Fintype V] (S : MSys V E Unit) (W : Clock) :
    ∀ n ≥ S.stab W, ∀ v : V, S.val1 W n v = S.limit (constClock W) v := by
  classical
  exact Nat.find_spec (eventually_eq_limit S (constClock W))

theorem stab_le [Fintype V] (S : MSys V E Unit) (W : Clock) {N : ℕ}
    (hN : ∀ n ≥ N, ∀ v : V, S.val1 W n v = S.limit (constClock W) v) :
    S.stab W ≤ N := by
  classical
  exact Nat.find_min' (eventually_eq_limit S (constClock W)) hN

theorem exists_ne_limit_of_stab_pos [Fintype V] (S : MSys V E Unit) (W : Clock)
    (hs : 0 < S.stab W) :
    ∃ v : V, S.val1 W (S.stab W - 1) v ≠ S.limit (constClock W) v := by
  classical
  have hlt : S.stab W - 1 < Nat.find (eventually_eq_limit S (constClock W)) := by
    change S.stab W - 1 < S.stab W
    omega
  have hmin : ¬ (∀ n ≥ S.stab W - 1, ∀ v : V, S.val1 W n v = S.limit (constClock W) v) :=
    Nat.find_min (eventually_eq_limit S (constClock W)) hlt
  push Not at hmin
  obtain ⟨n, hn, v, hv⟩ := hmin
  have heq : n = S.stab W - 1 := by
    by_contra hne
    have hge : S.stab W ≤ n := by omega
    exact hv (S.stab_spec W n hge v)
  subst heq
  exact ⟨v, hv⟩

/-- If base stabilization is `0`, every clock extension also stabilizes at `0`. -/
theorem stab_eq_zero_of_base_zero [Fintype V] (S : MSys V E Unit) (W : Clock)
    (hs : S.stab fullClock = 0) :
    S.stab W = 0 := by
  have hconst : ∀ n v, S.val1 W n v = S.limit (constClock fullClock) v := by
    intro n v
    rw [val_timeWarp]
    exact S.stab_spec fullClock (ticks W n) (by omega) v
  have hlim : ∀ v, S.limit (constClock W) v = S.limit (constClock fullClock) v := by
    intro v
    obtain ⟨N, hN⟩ := eventually_eq_limit_vertex S (constClock W) v
    rw [← hN N le_rfl]
    exact hconst N v
  exact Nat.eq_zero_of_le_zero (S.stab_le W fun n _ v => by rw [hlim]; exact hconst n v)

/-- **Sound Pacman Delay Formula.** Whenever `s = stab S fullClock > 0` and `W`
ticks at every level `m ≥ s`, stabilization under `W` shifts by exactly the
number of missing levels below `s`:
`stab S W = s + |{m < s : W m = false}|`. -/
theorem stab_eq_add_missing [Fintype V] (S : MSys V E Unit) {W : Clock}
    (hs : 0 < S.stab fullClock)
    (hW : ∀ m ≥ S.stab fullClock, W m = true) :
    S.stab W = S.stab fullClock +
      ((Finset.range (S.stab fullClock)).filter fun m => W m = false).card := by
  set s := S.stab fullClock
  set M := (Finset.range s).filter fun m => W m = false
  have hInf : IsInfinite W := fun N => ⟨max N s, le_max_left _ _, hW _ (le_max_right _ _)⟩
  have hlim : ∀ v, S.limit (constClock W) v = S.limit (constClock fullClock) v :=
    fun v => S.limit_eq_of_isInfinite hInf v
  have hle : S.stab W ≤ s + M.card := by
    apply S.stab_le W
    intro n hn v
    rw [val_timeWarp, hlim]
    have hticks : ticks W n = n - M.card := ticks_eq_sub_missing hW (by omega)
    exact S.stab_spec fullClock (ticks W n) (by omega) v
  have hge : s + M.card ≤ S.stab W := by
    by_contra hlt
    have hle' : S.stab W ≤ s + M.card - 1 := by omega
    obtain ⟨v, hv⟩ := S.exists_ne_limit_of_stab_pos fullClock hs
    have hval := S.stab_spec W (s + M.card - 1) hle' v
    rw [val_timeWarp, hlim] at hval
    have hticks : ticks W (s + M.card - 1) = s - 1 := by
      by_cases hM : M.card = 0
      · have hAll : ∀ m < s, W m = true := by
          intro m hm
          by_contra hnf
          have hmem : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, Bool.eq_false_iff.mpr hnf⟩
          have hpos := Finset.card_pos.mpr ⟨m, hmem⟩
          omega
        have heq : ticks W (s - 1) = s - 1 := by
          unfold ticks
          have hfilt : (Finset.range (s - 1)).filter (fun m => W m = true) = Finset.range (s - 1) := by
            apply Finset.filter_true_of_mem
            intro m hm
            exact hAll m (by rw [Finset.mem_range] at hm; omega)
          rw [hfilt, Finset.card_range]
        simpa [hM] using heq
      · have hge_s : s ≤ s + M.card - 1 := by omega
        have hsub : ticks W (s + M.card - 1) = (s + M.card - 1) - M.card :=
          ticks_eq_sub_missing hW hge_s
        omega
    rw [hticks] at hval
    exact hv hval
  omega

/-! ### Descent Defect on the Sound Axiom Lattice -/

/-- Vertices of `S` that are true in the base limit (sound axioms). -/
abbrev SoundVert (S : MSys V E Unit) :=
  { u : V // S.limit (constClock fullClock) u = true }

/-- The GL visibility clock of a finite set `A` of sound base axioms. -/
def axiomClock (S : MSys V E Unit) (A : Finset (SoundVert S)) : Clock :=
  fun m => decide (∀ u ∈ A, S.valBase m u.1 = true)

/-- Missing levels below `s = stab S fullClock` excised by sound axiom set `A`. -/
noncomputable def missingSet [Fintype V] (S : MSys V E Unit) (A : Finset (SoundVert S)) :
    Finset ℕ :=
  (Finset.range (S.stab fullClock)).filter fun m => S.axiomClock A m = false

theorem axiomClock_true_of_ge_stab [Fintype V] (S : MSys V E Unit)
    (A : Finset (SoundVert S)) {m : ℕ} (hm : S.stab fullClock ≤ m) :
    S.axiomClock A m = true := by
  unfold axiomClock
  simp only [decide_eq_true_iff]
  intro u _
  unfold valBase
  rw [S.stab_spec fullClock m hm u.1]
  exact u.2

theorem missingSet_union [Fintype V] (S : MSys V E Unit)
    (A B : Finset (SoundVert S)) :
    S.missingSet (A ∪ B) = S.missingSet A ∪ S.missingSet B := by
  ext m
  simp only [missingSet, axiomClock, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
    decide_eq_false_iff_not, not_forall]
  constructor
  · rintro ⟨hm, u, huA | huB, hne⟩
    · left; exact ⟨hm, u, huA, hne⟩
    · right; exact ⟨hm, u, huB, hne⟩
  · rintro (⟨hm, u, huA, hne⟩ | ⟨hm, u, huB, hne⟩)
    · exact ⟨hm, u, Or.inl huA, hne⟩
    · exact ⟨hm, u, Or.inr huB, hne⟩

theorem missingSet_inter_subset [Fintype V] (S : MSys V E Unit)
    (A B : Finset (SoundVert S)) :
    S.missingSet (A ∩ B) ⊆ S.missingSet A ∩ S.missingSet B := by
  intro m hm
  simp only [missingSet, axiomClock, Finset.mem_inter, Finset.mem_filter, Finset.mem_range,
    decide_eq_false_iff_not, not_forall] at hm ⊢
  rcases hm with ⟨hmr, u, ⟨huA, huB⟩, hne⟩
  exact ⟨⟨hmr, u, huA, hne⟩, ⟨hmr, u, huB, hne⟩⟩

/-- The stabilization time as a `Descent.ContextField` on the Boolean lattice
`Finset (SoundVert S)` of sound axiom extensions. -/
noncomputable def stabField [Fintype V] (S : MSys V E Unit) :
    Descent.ContextField (Finset (SoundVert S)) ℤ :=
  fun A => (S.stab (S.axiomClock A) : ℤ)

/-- **Exact Descent Defect Formula for Sound Axiom Extensions.**
When `0 < stab S fullClock`, the pairwise `Descent.defect` of `stabField S`
equals `|M_A ∩ M_B| - |M_{A ∩ B}|`: the count of failure levels killed
independently by `A \ B` and `B \ A`. -/
theorem defect_stabField_eq [Fintype V] (S : MSys V E Unit)
    (hs : 0 < S.stab fullClock) (A B : Finset (SoundVert S)) :
    Descent.defect (S.stabField) A B =
      ((S.missingSet A ∩ S.missingSet B).card : ℤ) - ((S.missingSet (A ∩ B)).card : ℤ) := by
  have hA := S.stab_eq_add_missing hs (fun m hm => S.axiomClock_true_of_ge_stab A hm)
  have hB := S.stab_eq_add_missing hs (fun m hm => S.axiomClock_true_of_ge_stab B hm)
  have hI := S.stab_eq_add_missing hs (fun m hm => S.axiomClock_true_of_ge_stab (A ∩ B) hm)
  have hU := S.stab_eq_add_missing hs (fun m hm => S.axiomClock_true_of_ge_stab (A ∪ B) hm)
  have hcard :
      (S.missingSet A ∪ S.missingSet B).card + (S.missingSet A ∩ S.missingSet B).card =
        (S.missingSet A).card + (S.missingSet B).card :=
    Finset.card_union_add_card_inter (S.missingSet A) (S.missingSet B)
  have hUeq : S.missingSet (A ∪ B) = S.missingSet A ∪ S.missingSet B := S.missingSet_union A B
  rw [Descent.defect_def]
  change (S.stab (S.axiomClock A) : ℤ) + (S.stab (S.axiomClock B) : ℤ) -
      (S.stab (S.axiomClock (A ∩ B)) : ℤ) - (S.stab (S.axiomClock (A ∪ B)) : ℤ) = _
  rw [hA, hB, hI, hU]
  change ((S.stab fullClock + (S.missingSet A).card : ℕ) : ℤ) +
      ((S.stab fullClock + (S.missingSet B).card : ℕ) : ℤ) -
      ((S.stab fullClock + (S.missingSet (A ∩ B)).card : ℕ) : ℤ) -
      ((S.stab fullClock + (S.missingSet (A ∪ B)).card : ℕ) : ℤ) = _
  rw [hUeq]
  omega

/-- **Non-Negativity of Sound Stabilization Defect.** Across every single-clock
system `S` and every pair of sound axiom sets `A, B`, `Descent.defect (stabField S) A B ≥ 0`. -/
theorem defect_stabField_nonneg [Fintype V] (S : MSys V E Unit)
    (A B : Finset (SoundVert S)) :
    0 ≤ Descent.defect (S.stabField) A B := by
  by_cases hs : 0 < S.stab fullClock
  · rw [S.defect_stabField_eq hs A B]
    have hle := Finset.card_le_card (S.missingSet_inter_subset A B)
    omega
  · have hz : S.stab fullClock = 0 := by omega
    rw [Descent.defect_def]
    change 0 ≤ (S.stab (S.axiomClock A) : ℤ) + (S.stab (S.axiomClock B) : ℤ) -
      (S.stab (S.axiomClock (A ∩ B)) : ℤ) - (S.stab (S.axiomClock (A ∪ B)) : ℤ)
    rw [S.stab_eq_zero_of_base_zero _ hz, S.stab_eq_zero_of_base_zero _ hz,
      S.stab_eq_zero_of_base_zero _ hz, S.stab_eq_zero_of_base_zero _ hz]
    simp

/-! ### Finite-Clock Freeze Law -/

/-- **Finite-Clock Freeze Theorem.** If `W` stops ticking past `N`, then for
every `n ≥ N`, `ticks W n = ticks W N`, so the system permanently freezes at
historical base snapshot `S.valBase (ticks W N) v`. -/
theorem ticks_eq_of_bounded {W : Clock} {N n : ℕ}
    (hW : ∀ m ≥ N, W m = false) (hNn : N ≤ n) :
    ticks W n = ticks W N := by
  induction n, hNn using Nat.le_induction with
  | base => rfl
  | succ k hNk ih =>
    rw [ticks_succ, hW k hNk]
    simpa using ih

theorem val1_freeze_of_bounded (S : MSys V E Unit) {W : Clock} {N n : ℕ}
    (hW : ∀ m ≥ N, W m = false) (hNn : N ≤ n) (v : V) :
    S.val1 W n v = S.valBase (ticks W N) v := by
  rw [val_timeWarp, ticks_eq_of_bounded hW hNn]

theorem limit_freeze_of_bounded (S : MSys V E Unit) {W : Clock} {N : ℕ}
    (hW : ∀ m ≥ N, W m = false) (v : V) :
    S.limit (constClock W) v = S.valBase (ticks W N) v := by
  obtain ⟨M, hM⟩ := eventually_eq_limit_vertex S (constClock W) v
  let K := max N M
  have h1 : S.val1 W K v = S.limit (constClock W) v := hM K (le_max_right _ _)
  rw [← h1]
  exact val1_freeze_of_bounded S hW (le_max_left _ _) v

/-- A finite clock whose total tick count reaches base stabilization `s`
preserves both limits and holes identically—only clocks starved strictly below
`s` can escape the Pacman treadmill. -/
theorem isHole_iff_of_bounded_ge_stab [Fintype V] (S : MSys V E Unit) {W : Clock} {N : ℕ}
    (hW : ∀ m ≥ N, W m = false) (hge : S.stab fullClock ≤ ticks W N) (v : V) :
    S.IsHole (constClock W) W v ↔ S.IsHole (constClock fullClock) fullClock v := by
  have hlim : S.limit (constClock W) v = S.limit (constClock fullClock) v := by
    rw [limit_freeze_of_bounded S hW v]
    exact S.stab_spec fullClock (ticks W N) hge v
  unfold IsHole
  rw [hlim]
  refine and_congr_right fun hlt => not_congr ?_
  unfold Provable
  constructor
  · intro h k _
    by_cases hk : k < S.stab fullClock
    · obtain ⟨m, _, hwm, htm⟩ := exists_tick_eq W (lt_of_lt_of_le hk hge)
      have hm := h m hwm
      change S.val1 W m v = true at hm
      rw [val_timeWarp, htm] at hm
      exact hm
    · change S.val1 fullClock k v = true
      rw [S.stab_spec fullClock k (by omega) v, hlt]
  · intro h m _
    change S.val1 W m v = true
    rw [val_timeWarp]
    exact h (ticks W m) rfl

end MSys

end Parallaxis
