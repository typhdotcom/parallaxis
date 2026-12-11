module

public import Parallaxis.Completion

/-!
# Distance-Halving, the Quantum Singleton Gap, and Radial Stratification

This module lifts `Completion.lean`'s classical `2 * t + 1` majority-encoding
threshold into a general coding-theoretic dichotomy comparing classical
repetition (`d = n`), known-erasure complementary recovery (Quantum MDS
`n = 2 * d - 1`), and unknown-skew syndrome decoding under the Quantum Singleton
bound (`n ≥ 2 * d - 1`):

1. **Operational Hamming-Ball Three-Phase Theorem (`unknownSkew_three_phase_hamming`)**:
   For a transversal tick (`∀ i, c0 i ≠ cev i`) on a block code of length `n`
   and distance `d` (`1 ≤ d ≤ n`, syndrome radius `t = (d - 1) / 2`), freezing
   `k` of `n` boundary clocks places the received word into:
   - `cev`'s unique decoding ball (`exactEvolution`) iff `k ≤ t`;
   - `c0`'s unique decoding ball (`exactFreeze`) iff `n - t ≤ k`;
   - strictly outside both decoding balls (`ambiguityGap`) iff `t < k < n - t`.
   The ambiguity gap has exact cardinality `unknownGapWidth n d = n - 2 * t - 1`.
2. **Classical Collapse Dichotomy (`unknownGapWidth_eq_zero_iff`)**:
   For `1 ≤ d ≤ n`, `unknownGapWidth n d = 0 ↔ d = n ∧ Odd n`. Classical
   majority encoding on `n = 2 * t + 1` clocks (`Completion.lean`) is the unique
   zero-gap regime.
3. **Quantum Singleton / No-Cloning Forced Gap (`quantum_singleton_forces_gap`,
   `erasureGapWidth_eq_zero_iff_mds`)**:
   Under the Quantum Singleton bound `2 * d - 1 ≤ n` (no-cloning halves max
   distance):
   - known-erasure recovery (`t_er = d - 1`) has zero gap iff `n = 2 * d - 1`
     (Quantum MDS complementary wedge switching, e.g., ADH `[[3,1,2]]_3` and
     HaPPY `[[5,1,3]]_2`);
   - unknown-skew recovery (`t = (d - 1) / 2`) is forced into an ambiguity gap
     of width `unknownGapWidth n d ≥ d - 1 ≥ 2 * t`, strictly positive for every
     `d ≥ 2`, and for odd `d = 2 * t + 1` satisfies `4 * t + 1 ≤ n` with exact
     saturation `unknownGapWidth n (2 * t + 1) = 2 * t ↔ n = 4 * t + 1`.
4. **Concatenation & Radial Horizon Stratification (`concat_preserves_singleton`,
   `radial_three_zone_coexistence`)**:
   Concatenating Singleton-bounded layers `(n₁, d₁)` and `(n₂, d₂)` preserves
   the Singleton bound (`2 * (d₁ * d₂) - 1 ≤ n₁ * n₂`), and any 3-layer radial
   hierarchy with frozen outer rind, gap intermediate shell, and active deep
   core realizes all three phases simultaneously across depth.
-/

@[expose] public section

namespace Parallaxis

/-! ### Section 1: Code Parameters, Radii, and Ambiguity Gap Sets -/

/-- Known-erasure recovery radius `t_er = d - 1` for a distance-`d` code. -/
def erasureRadius (d : ℕ) : ℕ :=
  d - 1

/-- Unknown-location error/skew recovery radius `t = ⌊(d - 1) / 2⌋`. -/
def unknownRadius (d : ℕ) : ℕ :=
  (d - 1) / 2

/-- Frozen-clock counts strictly between known-erasure active and frozen thresholds. -/
def erasureGapSet (n d : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => erasureRadius d < k ∧ k < n - erasureRadius d

/-- Frozen-clock counts strictly between unknown-skew active and frozen decoding balls. -/
def unknownGapSet (n d : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => unknownRadius d < k ∧ k < n - unknownRadius d

/-- Number of frozen-clock counts in the known-erasure ambiguity gap. -/
def erasureGapWidth (n d : ℕ) : ℕ :=
  (erasureGapSet n d).card

/-- Number of frozen-clock counts in the unknown-skew ambiguity gap. -/
def unknownGapWidth (n d : ℕ) : ℕ :=
  (unknownGapSet n d).card

private theorem card_filter_lt_lt_range (n a b : ℕ) (hbn : b ≤ n + 1) :
    ((Finset.range (n + 1)).filter fun k => a < k ∧ k < b).card = b - a - 1 := by
  have heq :
      ((Finset.range (n + 1)).filter fun k => a < k ∧ k < b) = Finset.Ioo a b := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [heq, Nat.card_Ioo]

private theorem card_filter_lt_lt_range_empty (n a b : ℕ) (hba : b ≤ a + 1) :
    ((Finset.range (n + 1)).filter fun k => a < k ∧ k < b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [Finset.mem_filter] at hk
  omega

/-- Exact cardinality of the unknown-skew ambiguity gap for any `1 ≤ d ≤ n`. -/
theorem unknownGapWidth_eq (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    unknownGapWidth n d = n - 2 * unknownRadius d - 1 := by
  unfold unknownGapWidth unknownGapSet unknownRadius
  have hle : n - (d - 1) / 2 ≤ n + 1 := by omega
  rw [card_filter_lt_lt_range n ((d - 1) / 2) (n - (d - 1) / 2) hle]
  omega

/-- Exact cardinality of the known-erasure ambiguity gap under the Singleton bound. -/
theorem erasureGapWidth_eq (n d : ℕ) (hd : 1 ≤ d) (hsing : 2 * d - 1 ≤ n) :
    erasureGapWidth n d = n - 2 * (d - 1) - 1 := by
  unfold erasureGapWidth erasureGapSet erasureRadius
  by_cases hmds : n = 2 * d - 1
  · subst hmds
    have hle : (2 * d - 1) - (d - 1) ≤ (d - 1) + 1 := by omega
    rw [card_filter_lt_lt_range_empty (2 * d - 1) (d - 1) ((2 * d - 1) - (d - 1)) hle]
    omega
  · have hle : n - (d - 1) ≤ n + 1 := by omega
    rw [card_filter_lt_lt_range n (d - 1) (n - (d - 1)) hle]
    omega

/-! ### Section 2: Operational Hamming-Ball Three-Phase Classification -/

/-- Hamming distance between two `n`-clock codewords. -/
def hammingDist {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Transversal word produced when clocks in `frozen` stay at `c0` and active clocks
advance to `cev`. -/
def frozenMix {n : ℕ} {α : Type*} (c0 cev : Fin n → α) (frozen : Finset (Fin n)) :
    Fin n → α :=
  fun i => if i ∈ frozen then c0 i else cev i

theorem hammingDist_frozenMix_cev {n : ℕ} {α : Type*} [DecidableEq α]
    (c0 cev : Fin n → α) (htrans : ∀ i, c0 i ≠ cev i) (frozen : Finset (Fin n)) :
    hammingDist (frozenMix c0 cev frozen) cev = frozen.card := by
  unfold hammingDist frozenMix
  have heq : (Finset.univ.filter fun i : Fin n => (if i ∈ frozen then c0 i else cev i) ≠ cev i) =
      frozen := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ frozen
    · simp [hi, htrans i]
    · simp [hi]
  rw [heq]

theorem hammingDist_frozenMix_c0 {n : ℕ} {α : Type*} [DecidableEq α]
    (c0 cev : Fin n → α) (htrans : ∀ i, c0 i ≠ cev i) (frozen : Finset (Fin n)) :
    hammingDist (frozenMix c0 cev frozen) c0 = n - frozen.card := by
  unfold hammingDist frozenMix
  have heq : (Finset.univ.filter fun i : Fin n => (if i ∈ frozen then c0 i else cev i) ≠ c0 i) =
      frozenᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    by_cases hi : i ∈ frozen
    · simp [hi]
    · simp [hi, Ne.symm (htrans i)]
  rw [heq, Finset.card_compl, Fintype.card_fin]

/-- Three dynamical phases of boundary-clocked bulk decoding. -/
inductive ClockPhase where
  | exactEvolution
  | ambiguityGap
  | exactFreeze
  deriving DecidableEq, Repr

/-- Phase assigned to `k` frozen clocks in a length-`n`, distance-`d` unknown-skew code. -/
def classifyUnknownSkew (n d k : ℕ) : ClockPhase :=
  if k ≤ unknownRadius d then .exactEvolution
  else if n - unknownRadius d ≤ k then .exactFreeze
  else .ambiguityGap

/-- **Operational Three-Phase Hamming-Ball Theorem.**
For any transversal tick (`∀ i, c0 i ≠ cev i`) on a code with `1 ≤ d ≤ n` and
syndrome radius `t = unknownRadius d`, the word `w = frozenMix c0 cev frozen`
with `k = frozen.card` frozen clocks obeys an exact 3-phase partition:
- `exactEvolution` iff `w` lies in `cev`'s radius-`t` ball (and strictly outside `c0`'s);
- `exactFreeze` iff `w` lies in `c0`'s radius-`t` ball (and strictly outside `cev`'s);
- `ambiguityGap` iff `w` lies strictly outside both decoding balls (equivalently
  `k ∈ unknownGapSet n d`). -/
theorem unknownSkew_three_phase_hamming {n : ℕ} {α : Type*} [DecidableEq α]
    (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (c0 cev : Fin n → α) (htrans : ∀ i, c0 i ≠ cev i)
    (frozen : Finset (Fin n)) :
    let w := frozenMix c0 cev frozen
    let k := frozen.card
    let t := unknownRadius d
    (classifyUnknownSkew n d k = .exactEvolution ↔ hammingDist w cev ≤ t) ∧
    (classifyUnknownSkew n d k = .exactFreeze ↔ hammingDist w c0 ≤ t) ∧
    (classifyUnknownSkew n d k = .ambiguityGap ↔
      t < hammingDist w cev ∧ t < hammingDist w c0) ∧
    (classifyUnknownSkew n d k = .ambiguityGap ↔ k ∈ unknownGapSet n d) ∧
    (hammingDist w cev ≤ t → t < hammingDist w c0) ∧
    (hammingDist w c0 ≤ t → t < hammingDist w cev) := by
  dsimp only
  have hcev := hammingDist_frozenMix_cev c0 cev htrans frozen
  have hc0 := hammingDist_frozenMix_c0 c0 cev htrans frozen
  have hkn : frozen.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ frozen
  have h2t : 2 * unknownRadius d < n := by
    unfold unknownRadius
    omega
  rw [hcev, hc0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold classifyUnknownSkew
    split_ifs <;> simp <;> omega
  · unfold classifyUnknownSkew
    split_ifs <;> simp <;> omega
  · unfold classifyUnknownSkew
    split_ifs <;> simp <;> omega
  · unfold classifyUnknownSkew unknownGapSet
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> simp <;> omega
  · intro h
    omega
  · intro h
    omega

/-! ### Section 3: Classical Collapse vs. Quantum Singleton Distance-Halving -/

/-- **Classical Collapse Dichotomy.**
Among all codes with `1 ≤ d ≤ n`, the unknown-skew ambiguity gap vanishes
(`unknownGapWidth n d = 0`) if and only if `d = n` and `n` is odd — i.e., the
classical `2 * t + 1` repetition regime of `Completion.lean`. -/
theorem unknownGapWidth_eq_zero_iff (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    unknownGapWidth n d = 0 ↔ d = n ∧ Odd n := by
  rw [unknownGapWidth_eq n d hd hdn]
  unfold unknownRadius
  constructor
  · intro h0
    have hle : n - 1 ≤ 2 * ((d - 1) / 2) := by omega
    have h2 : 2 * ((d - 1) / 2) ≤ d - 1 := by omega
    have hdn_eq : d = n := by omega
    refine ⟨hdn_eq, (n - 1) / 2, ?_⟩
    omega
  · rintro ⟨rfl, ⟨t, ht⟩⟩
    omega

/-- **Classical Majority Specialization (`Completion.lean` bridge).**
At `d = n = 2 * t + 1`, the unknown-skew ambiguity gap is empty and every
frozen-clock count `k` falls strictly into `exactEvolution` (`k ≤ t`, matching
`majEncode_exact_recovery`) or `exactFreeze` (`t + 1 ≤ k`, matching
`majEncode_freezes_at_threshold`). -/
theorem classical_majority_two_phase (t k : ℕ) :
    unknownGapWidth (2 * t + 1) (2 * t + 1) = 0 ∧
    (classifyUnknownSkew (2 * t + 1) (2 * t + 1) k = .exactEvolution ↔ k ≤ t) ∧
    (classifyUnknownSkew (2 * t + 1) (2 * t + 1) k = .exactFreeze ↔ t + 1 ≤ k) := by
  have hrad : unknownRadius (2 * t + 1) = t := by
    unfold unknownRadius
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact (unknownGapWidth_eq_zero_iff (2 * t + 1) (2 * t + 1) (by omega) le_rfl).mpr
      ⟨rfl, t, rfl⟩
  · unfold classifyUnknownSkew
    rw [hrad]
    split_ifs <;> simp <;> omega
  · unfold classifyUnknownSkew
    rw [hrad]
    split_ifs <;> simp <;> omega

/-- **Known-Erasure MDS Cliff Characterization.**
Under the Quantum Singleton bound `2 * d - 1 ≤ n` (`1 ≤ d`), known-erasure
complementary recovery has zero ambiguity gap if and only if the code saturates
the Singleton bound (`n = 2 * d - 1`, Quantum MDS). -/
theorem erasureGapWidth_eq_zero_iff_mds (n d : ℕ) (hd : 1 ≤ d) (hsing : 2 * d - 1 ≤ n) :
    erasureGapWidth n d = 0 ↔ n = 2 * d - 1 := by
  rw [erasureGapWidth_eq n d hd hsing]
  omega

/-- **Quantum Singleton / No-Cloning Forced Gap Theorem.**
For any code obeying the Quantum Singleton bound `2 * d - 1 ≤ n` (`1 ≤ d`),
distance halving forces an unknown-skew ambiguity gap of width at least
`d - 1 ≥ 2 * unknownRadius d`. For odd distance `d = 2 * t + 1`, this forces
`4 * t + 1 ≤ n` and `2 * t ≤ unknownGapWidth n (2 * t + 1)`, with exact
saturation iff `n = 4 * t + 1`. -/
theorem quantum_singleton_forces_gap (n d : ℕ) (hd : 1 ≤ d) (hsing : 2 * d - 1 ≤ n) :
    d - 1 ≤ unknownGapWidth n d ∧
    2 * unknownRadius d ≤ unknownGapWidth n d := by
  have hdn : d ≤ n := by omega
  rw [unknownGapWidth_eq n d hd hdn]
  unfold unknownRadius
  omega

/-- **Sharp `4 * t + 1` Saturation Theorem.**
For any Quantum Singleton code of odd distance `d = 2 * t + 1`:
1. `4 * t + 1 ≤ n`;
2. `2 * t ≤ unknownGapWidth n (2 * t + 1)`;
3. `unknownGapWidth n (2 * t + 1) = 2 * t ↔ n = 4 * t + 1`. -/
theorem quantum_singleton_odd_saturation (n t : ℕ) (hsing : 2 * (2 * t + 1) - 1 ≤ n) :
    4 * t + 1 ≤ n ∧
    2 * t ≤ unknownGapWidth n (2 * t + 1) ∧
    (unknownGapWidth n (2 * t + 1) = 2 * t ↔ n = 4 * t + 1) := by
  have hdn : 2 * t + 1 ≤ n := by omega
  have hgw := unknownGapWidth_eq n (2 * t + 1) (by omega) hdn
  have hrad : unknownRadius (2 * t + 1) = t := by
    unfold unknownRadius
    omega
  rw [hgw, hrad]
  omega

/-- No non-trivial Singleton-bounded quantum code (`d ≥ 2`) can have a zero-width
unknown-skew cliff. -/
theorem quantum_singleton_forbids_zero_gap (n d : ℕ) (hd : 2 ≤ d) (hsing : 2 * d - 1 ≤ n) :
    0 < unknownGapWidth n d := by
  have h := (quantum_singleton_forces_gap n d (by omega) hsing).1
  omega

/-! ### Section 4: Concrete Holographic Code Specializations -/

/-- 3-qutrit ADH code `[[3,1,2]]_3`: zero known-erasure gap (exact 2-of-3 wedge
switching), but unknown-skew gap width `2` (`{1, 2}`). -/
theorem adh_312_gap_profile :
    erasureGapWidth 3 2 = 0 ∧
    unknownRadius 2 = 0 ∧
    unknownGapWidth 3 2 = 2 ∧
    unknownGapSet 3 2 = {1, 2} := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact (erasureGapWidth_eq_zero_iff_mds 3 2 (by omega) (by omega)).mpr rfl
  · rw [unknownGapWidth_eq 3 2 (by omega) (by omega)]; rfl
  · decide

/-- `[[5,1,3]]_2` HaPPY pentagon code: zero known-erasure gap, `t = 1` unknown
error radius, and exact unknown-skew gap `{2, 3}` of width `2 = 2 * t`. -/
theorem happy_513_gap_profile :
    erasureGapWidth 5 3 = 0 ∧
    unknownRadius 3 = 1 ∧
    unknownGapWidth 5 3 = 2 ∧
    unknownGapSet 5 3 = {2, 3} := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact (erasureGapWidth_eq_zero_iff_mds 5 3 (by omega) (by omega)).mpr rfl
  · rw [unknownGapWidth_eq 5 3 (by omega) (by omega)]; rfl
  · decide

/-- `[[9,1,5]]_q` qudit Reed-Solomon MDS code (`t = 2`, `n = 4 * t + 1 = 9`):
zero known-erasure gap and exact unknown-skew gap `{3, 4, 5, 6}` of width `4`. -/
theorem qudit_mds_915_gap_profile :
    erasureGapWidth 9 5 = 0 ∧
    unknownRadius 5 = 2 ∧
    unknownGapWidth 9 5 = 4 ∧
    unknownGapSet 9 5 = {3, 4, 5, 6} := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact (erasureGapWidth_eq_zero_iff_mds 9 5 (by omega) (by omega)).mpr rfl
  · rw [unknownGapWidth_eq 9 5 (by omega) (by omega)]; rfl
  · decide

/-! ### Section 5: Concatenation & Radial Stretched-Horizon Stratification -/

/-- A Singleton-bounded holographic code layer `(n, d)` with `1 ≤ d` and `2 * d - 1 ≤ n`. -/
structure SingletonLayer where
  n : ℕ
  d : ℕ
  hd_pos : 1 ≤ d
  hsingleton : 2 * d - 1 ≤ n

/-- Concatenation of two Singleton-bounded layers `(n₁, d₁)` and `(n₂, d₂)`
produces `(n₁ * n₂, d₁ * d₂)` and preserves the Quantum Singleton bound. -/
def concatLayer (L₁ L₂ : SingletonLayer) : SingletonLayer where
  n := L₁.n * L₂.n
  d := L₁.d * L₂.d
  hd_pos := Nat.mul_pos L₁.hd_pos L₂.hd_pos
  hsingleton := by
    have h1 : 2 * L₁.d - 1 ≤ L₁.n := L₁.hsingleton
    have h2 : 2 * L₂.d - 1 ≤ L₂.n := L₂.hsingleton
    have hmul : (2 * L₁.d - 1) * (2 * L₂.d - 1) ≤ L₁.n * L₂.n :=
      Nat.mul_le_mul h1 h2
    have hbound : 2 * (L₁.d * L₂.d) - 1 ≤ (2 * L₁.d - 1) * (2 * L₂.d - 1) := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le L₁.hd_pos
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le L₂.hd_pos
      rw [ha, hb]
      have h1' : 2 * (1 + a) - 1 = 2 * a + 1 := by omega
      have h2' : 2 * (1 + b) - 1 = 2 * b + 1 := by omega
      have h3' : 2 * ((1 + a) * (1 + b)) - 1 = 2 * a * b + 2 * a + 2 * b + 1 := by
        have : 2 * ((1 + a) * (1 + b)) = (2 * a * b + 2 * a + 2 * b + 1) + 1 := by ring
        omega
      rw [h1', h2', h3']
      nlinarith
    exact le_trans hbound hmul

/-- Concatenation of non-trivial (`d ≥ 2`) Singleton layers is strictly sub-MDS
(`2 * (d₁ * d₂) - 1 < n₁ * n₂`), strictly widening both the erasure and
unknown-skew gaps. -/
theorem concatLayer_strictly_subMDS (L₁ L₂ : SingletonLayer)
    (hd1 : 2 ≤ L₁.d) (hd2 : 2 ≤ L₂.d) :
    2 * (concatLayer L₁ L₂).d - 1 < (concatLayer L₁ L₂).n ∧
    0 < erasureGapWidth (concatLayer L₁ L₂).n (concatLayer L₁ L₂).d := by
  have h1 : 2 * L₁.d - 1 ≤ L₁.n := L₁.hsingleton
  have h2 : 2 * L₂.d - 1 ≤ L₂.n := L₂.hsingleton
  have hmul : (2 * L₁.d - 1) * (2 * L₂.d - 1) ≤ L₁.n * L₂.n :=
    Nat.mul_le_mul h1 h2
  have hstrict : 2 * (L₁.d * L₂.d) - 1 < (2 * L₁.d - 1) * (2 * L₂.d - 1) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd1
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hd2
    rw [ha, hb]
    have h1' : 2 * (2 + a) - 1 = 2 * a + 3 := by omega
    have h2' : 2 * (2 + b) - 1 = 2 * b + 3 := by omega
    have h3' : 2 * ((2 + a) * (2 + b)) - 1 = 2 * a * b + 4 * a + 4 * b + 7 := by
      have : 2 * ((2 + a) * (2 + b)) = (2 * a * b + 4 * a + 4 * b + 7) + 1 := by ring
      omega
    rw [h1', h2', h3']
    nlinarith
  have hlt : 2 * (concatLayer L₁ L₂).d - 1 < (concatLayer L₁ L₂).n :=
    lt_of_lt_of_le hstrict hmul
  refine ⟨hlt, ?_⟩
  rw [erasureGapWidth_eq (concatLayer L₁ L₂).n (concatLayer L₁ L₂).d
    (concatLayer L₁ L₂).hd_pos (concatLayer L₁ L₂).hsingleton]
  have := (concatLayer L₁ L₂).hd_pos
  omega

/-- **Three-Zone Radial Stratification Theorem.**
In any 3-layer Singleton-bounded radial code `(outer, mid, core)` where the
middle shell corrects at least one unknown skew (`1 ≤ unknownRadius mid.d`),
the middle shell has a non-empty stretched-horizon ambiguity gap of width at
least `2 * unknownRadius mid.d ≥ 2`, and choosing `k_out ≥ outer.n - t_out`,
`k_mid ∈ unknownGapSet mid.n mid.d`, and `k_core ≤ t_core` realizes frozen
outer rind, stretched-horizon gap shell, and active deep core simultaneously. -/
theorem radial_three_zone_coexistence
    (outer mid core : SingletonLayer)
    (hmid : 1 ≤ unknownRadius mid.d) :
    2 ≤ unknownGapWidth mid.n mid.d ∧
    ∃ k_out k_mid k_core : ℕ,
      k_out ≤ outer.n ∧ k_mid ≤ mid.n ∧ k_core ≤ core.n ∧
      classifyUnknownSkew outer.n outer.d k_out = .exactFreeze ∧
      classifyUnknownSkew mid.n mid.d k_mid = .ambiguityGap ∧
      classifyUnknownSkew core.n core.d k_core = .exactEvolution := by
  have hgap := (quantum_singleton_forces_gap mid.n mid.d mid.hd_pos mid.hsingleton).2
  have hge2 : 2 ≤ unknownGapWidth mid.n mid.d := by omega
  refine ⟨hge2, outer.n, unknownRadius mid.d + 1, 0, le_rfl, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
  · have := mid.hsingleton
    unfold unknownRadius at hmid ⊢
    omega
  · unfold classifyUnknownSkew
    have := outer.hsingleton
    have := outer.hd_pos
    unfold unknownRadius
    split_ifs <;> first | rfl | omega
  · unfold classifyUnknownSkew
    have := mid.hsingleton
    have := mid.hd_pos
    unfold unknownRadius at hmid ⊢
    split_ifs <;> first | rfl | omega
  · unfold classifyUnknownSkew
    simp

end Parallaxis
