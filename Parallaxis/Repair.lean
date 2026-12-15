module

public import Parallaxis.Interval

/-!
# Fair clocks on functional reference graphs

A twist is an initially false literal. Record only whether a vertex's
outgoing box has died. The radius test below works even for components
that never encounter a twist.
-/

@[expose] public section

namespace Parallaxis.Repair

variable {V : Type*} (next : V → V) (tw : V → Prop) (tick : V → ℕ → Prop)

/-- Death of the outgoing box by level n, relative to the initial state. -/
def flip : ℕ → V → Prop
  | 0, _ => False
  | n + 1, i => flip n i ∨ (tick i n ∧
    ((tw i ∧ ¬ flip n (next i)) ∨ (¬ tw i ∧ flip n (next i))))

def dies (i : V) := ∃ n, flip next tw tick n i
def Fair := ∀ i m, ∃ n, m ≤ n ∧ tick i n

theorem stays {i : V} {n m : ℕ} (hn : flip next tw tick n i) (h : n ≤ m) :
    flip next tw tick m i := by
  induction h with
  | refl => exact hn
  | step _ ih => exact Or.inl ih

theorem follow (hf : Fair tick) (i : V) (ht : ¬ tw i) :
    dies next tw tick i ↔ dies next tw tick (next i) := by
  constructor
  · rintro ⟨n, h⟩
    induction n with
    | zero => exact False.elim h
    | succ n ih =>
      rcases h with h | ⟨_, (⟨h, _⟩ | ⟨_, h⟩)⟩
      · exact ih h
      · exact False.elim (ht h)
      · exact ⟨n, h⟩
  · rintro ⟨m, h⟩
    obtain ⟨n, hmn, htick⟩ := hf i m
    exact ⟨n + 1, Or.inr ⟨htick, Or.inr ⟨ht, stays next tw tick h hmn⟩⟩⟩

theorem required (i : V) (ht : tw i) (hs : ¬ dies next tw tick i)
    (n : ℕ) (h : tick i n) : flip next tw tick n (next i) := by
  apply Classical.byContradiction
  intro hnot
  exact hs ⟨n + 1, Or.inr ⟨h, Or.inl ⟨ht, hnot⟩⟩⟩

theorem independent (hf : Fair tick) (i : V) (ht : tw i) (hs : ¬ dies next tw tick i) :
    dies next tw tick (next i) := by
  obtain ⟨n, _, h⟩ := hf i 0
  exact ⟨n, required next tw tick i ht hs n h⟩

def Broken (i : V) := ¬ (tw i ↔ ¬ (dies next tw tick i ↔ dies next tw tick (next i)))

theorem broken_iff (hf : Fair tick) (i : V) :
    Broken next tw tick i ↔ tw i ∧ dies next tw tick i ∧ dies next tw tick (next i) := by
  have a := follow next tw tick hf i
  have b := independent next tw tick hf i
  unfold Broken
  grind

/-- Some twist occurs among the first n edges, starting at i. -/
def Near : ℕ → V → Prop
  | 0, _ => False
  | n + 1, i => tw i ∨ Near n (next i)

theorem near_iff (n : ℕ) (i : V) :
    Near next tw n i ↔ ∃ j < n, tw (next^[j] i) := by
  induction n generalizing i with
  | zero => simp [Near]
  | succ n ih =>
    rw [Near, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, h⟩
    · rintro ⟨_ | j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, h⟩

theorem near_mono {n m : ℕ} {i : V} (h : Near next tw n i) (le : n ≤ m) :
    Near next tw m i := by
  obtain ⟨j, hj, t⟩ := (near_iff next tw _ _).mp h
  exact (near_iff next tw _ _).mpr ⟨j, hj.trans_le le, t⟩

theorem earliest (n : ℕ) (i : V) (h : flip next tw tick n i) : Near next tw n i := by
  induction n generalizing i with
  | zero => exact False.elim h
  | succ n ih =>
    rcases h with h | ⟨_, (⟨ht, _⟩ | ⟨_, h⟩)⟩
    · exact near_mono next tw (ih i h) (Nat.le_succ _)
    · exact Or.inl ht
    · exact Or.inr (ih _ h)

/-- Each edge ticks at least once by level D. Later gaps are unrestricted. -/
def Cap (D : ℕ) := ∀ i, ∃ n ≤ D, tick i n

/-- Keep means the outgoing box survives forever. On a twist-free forward
orbit it must survive. The budget concerns the *next* twist after a survivor. -/
structure Allowed (keep : V → Prop) (D : ℕ) : Prop where
  copy : ∀ i, ¬ tw i → (keep i ↔ keep (next i))
  sep : ∀ i, tw i → keep i → ¬ keep (next i)
  reach : ∀ i, ¬ keep i → ∃ n, Near next tw n i
  budget : ∀ i, tw i → keep i → Near next tw D (next i)

def survives (i : V) := ¬ dies next tw tick i

theorem necessary (hf : Fair tick) {D : ℕ} (cap : Cap tick D) :
    Allowed next tw (survives next tw tick) D where
  copy i ht := not_congr (follow next tw tick hf i ht)
  sep i ht hs h := h (independent next tw tick hf i ht hs)
  reach i h := by
    obtain ⟨n, hn⟩ := (Classical.byContradiction h : dies next tw tick i)
    exact ⟨n, earliest next tw tick n i hn⟩
  budget i ht hs := by
    obtain ⟨n, hn, h⟩ := cap i
    exact near_mono next tw (earliest next tw tick n _ (required next tw tick i ht hs n h)) hn

/-- Only surviving twists need the delayed clock. -/
def schedule (keep : V → Prop) (D : ℕ) (i : V) (n : ℕ) :=
  (tw i ∧ keep i) → D ≤ n

theorem schedule_fair (keep : V → Prop) (D : ℕ) : Fair (schedule tw keep D) :=
  fun _ m => ⟨max m D, le_max_left _ _, fun _ => le_max_right _ _⟩

theorem schedule_cap (keep : V → Prop) (D : ℕ) : Cap (schedule tw keep D) D :=
  fun _ => ⟨D, le_rfl, fun _ => le_rfl⟩

variable {next tw} {keep : V → Prop} {D : ℕ}

theorem realize (a : Allowed next tw keep D) (n : ℕ) (i : V) :
    flip next tw (schedule tw keep D) n i ↔ ¬ keep i ∧ Near next tw n i := by
  induction n generalizing i with
  | zero => simp [flip, Near]
  | succ n ih =>
    rw [flip, ih i, ih (next i), Near]
    unfold schedule
    have old := fun h : Near next tw n i => near_mono next tw h (Nat.le_succ n)
    rw [Near] at old
    by_cases ht : tw i
    · by_cases h : keep i
      · have sep := a.sep i ht h
        have b := fun le : D ≤ n => near_mono next tw (a.budget i ht h) le
        grind
      · cases n with
        | zero => simp [Near, ht, h]
        | succ n => simp [Near, ht, h]
    · have hc := a.copy i ht
      grind

theorem realize_survivors (a : Allowed next tw keep D) :
    survives next tw (schedule tw keep D) = keep := by
  funext i
  simp only [survives, dies, realize a, exists_and_left]
  exact propext (by have h := a.reach i; tauto)

theorem attainable_iff :
    (∃ t, Fair t ∧ Cap t D ∧ survives next tw t = keep) ↔ Allowed next tw keep D := by
  constructor
  · rintro ⟨t, hf, hc, rfl⟩
    exact necessary next tw t hf hc
  · intro a
    exact ⟨_, schedule_fair tw keep D, schedule_cap tw keep D, realize_survivors a⟩

/-- Same eventual outcome, earliest changes, and no increase in first-tick budget. -/
theorem compress (hf : Fair tick) (hc : Cap tick D) :
    let t := schedule tw (survives next tw tick) D
    Fair t ∧ Cap t D ∧ survives next tw t = survives next tw tick ∧
    ∀ n i, flip next tw t n i ↔ dies next tw tick i ∧ Near next tw n i := by
  have a := necessary next tw tick hf hc
  exact ⟨schedule_fair tw _ D, schedule_cap tw _ D, realize_survivors a,
    fun n i => by simpa only [survives, not_not] using realize a n i⟩


/-- One shared fair clock loses every twist at the first simultaneous tick. -/
theorem shared (hf : Fair tick) (sync : ∀ i j n, tick i n ↔ tick j n) (i : V) (ht : tw i) :
    dies next tw tick i := by
  classical
  obtain ⟨m, _, hm⟩ := hf i 0
  have ex : ∃ n, tick i n := ⟨m, hm⟩
  have clear (n : ℕ) (le : n ≤ Nat.find ex) (j : V) : ¬ flip next tw tick n j := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rintro (h | ⟨h, _⟩)
      · exact ih (by omega) h
      · exact Nat.find_min ex le ((sync j i n).mp h)
  exact ⟨Nat.find ex + 1, Or.inr ⟨Nat.find_spec ex, Or.inl ⟨ht, clear _ le_rfl _⟩⟩⟩

end Parallaxis.Repair
