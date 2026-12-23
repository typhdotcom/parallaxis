module

public import Parallaxis.TimeWarp
public import Descent.Core.Gauge

/-!
# Certified Two-Clock Monsters and Signed `Descent` Defects

Every witness below is machine-checked directly against `MSys.val`, `MSys.limit`,
`MSys.IsHole`, and `Descent.defect` (no external oracle, no `sorry`):

1. **General stabilization certificate (`val_const_from`)**: if at level `M` every
   edge is either already dead (`¬ boxAt W e M`) or has its literal true at `M`,
   then `S.val W n = S.val W M` for all `n ≥ M`, immediately certifying exact
   limits, exact stabilization time, and exact hole counts.
2. **Vacuum Ignition (`ignitionSys`, 3 vertices)**: synchronized clocks (`M = ∅`)
   stay a dead vacuum (`stab = 0`, `holes = 0`, `limit = (true, true, true)`).
   Skipping only level `0` on clock 1 (`M = {0}`, i.e. `Con(T)`) ignites the
   system to `stab = 4`, `holes = 2`, and flips `limit 0` from `true` to `false`.
3. **100% Sound Hole Catalysis (`catalysisSys`, 3 vertices)**: on the sound
   skip-set lattice `Finset (Fin 3)`, `Descent.defect = +3` (`0, 3, 0, 0`).
4. **100% Sound Hole Rebound (`reboundSys`, 3 vertices)**: `Descent.defect = -4`
   (`3, 1, 1, 3`), showing sound two-clock hole counts are neither valuations nor
   signed in one direction.
5. **Arbitrary-Skip Negative Stabilization Defect (`negStabSys`, 3 vertices)**:
   `Descent.defect = -5 < 0` (`4, 3, 2, 6`) on `Finset (Fin 3)` with elapsed
   `stab = 6`. Note that arbitrary skip sets can also produce negative defects
   and elapsed `stab > n + 1` with a single clock; see `Parallaxis.Separations`
   for both single-clock negative controls and the true common-domain /
   active-change two-clock separations.
6. **1-Clock Finite-Clock Catalysis (`finiteCatSys`, 4 vertices)**: mixing a
   true-in-limit hole (`x0`) and a false-in-limit anti-hole (`x3`) remains
   GL-consistent (`W = {0, 1}`), freezes below `s = 3`, and gives `D_holes = +1`.
-/

@[expose] public section

namespace Parallaxis

namespace MSys

variable {V E C : Type*} [Fintype E] [DecidableEq V]

/-- **Stabilization certificate.** If at level `M` every edge `e` either has
its box already dead or its literal holding at `M`, then `S.val W` and every
`S.boxAt W e` remain constant for all `n ≥ M`. -/
theorem val_const_from (S : MSys V E C) (W : C → Clock) (M : ℕ)
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M) :
    ∀ k : ℕ, (∀ v : V, S.val W (M + k) v = S.val W M v) ∧
             (∀ e : E, S.boxAt W e (M + k) ↔ S.boxAt W e M) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihv, ihb⟩
    have hb_succ : ∀ e : E, S.boxAt W e (M + k + 1) ↔ S.boxAt W e M := by
      intro e
      rw [boxAt_succ, ihb e]
      constructor
      · exact fun h => h.1
      · intro hbox
        refine ⟨hbox, fun _ => ?_⟩
        rcases hM e with hdead | hlit
        · exact absurd hbox hdead
        · unfold lit at hlit ⊢
          rw [ihv (S.tgt e)]
          exact hlit
    refine ⟨fun v => ?_, fun e => by rw [← Nat.add_assoc]; exact hb_succ e⟩
    rw [val_eq, val_eq]
    congr 1
    apply decide_eq_decide.mpr
    refine forall₂_congr fun e _ => ?_
    rw [← Nat.add_assoc, decide_eq_decide.mpr (hb_succ e)]

theorem val_eq_of_ge_cert (S : MSys V E C) (W : C → Clock) {M n : ℕ}
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M) (hMn : M ≤ n) (v : V) :
    S.val W n v = S.val W M v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMn
  exact (val_const_from S W M hM k).1 v

theorem limit_eq_of_cert (S : MSys V E C) (W : C → Clock) {M : ℕ}
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M) (v : V) :
    S.limit W v = S.val W M v := by
  obtain ⟨K₀, hK₀⟩ := eventually_eq_limit_vertex S W v
  let K := max M K₀
  rw [← hK₀ K (le_max_right _ _)]
  exact val_eq_of_ge_cert S W hM (le_max_left _ _) v

/-- Exact stabilization time for an arbitrary multi-clock `MSys`. -/
noncomputable def stabM [Fintype V] (S : MSys V E C) (W : C → Clock) : ℕ := by
  classical
  exact Nat.find (eventually_eq_limit S W)

theorem stabM_eq_zero_of_cert [Fintype V] (S : MSys V E C) (W : C → Clock) {M : ℕ}
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M)
    (hpre : ∀ k : Fin M, ∀ v : V, S.val W k.1 v = S.val W M v) :
    S.stabM W = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  refine Nat.find_min' (eventually_eq_limit S W) fun n _ v => ?_
  rw [limit_eq_of_cert S W hM v]
  by_cases hlt : n < M
  · exact hpre ⟨n, hlt⟩ v
  · exact val_eq_of_ge_cert S W hM (by omega) v

theorem stabM_eq_of_cert [Fintype V] (S : MSys V E C) (W : C → Clock) {N M : ℕ}
    (hpos : 0 < N)
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M)
    (hpre : ∀ k : Fin M, N ≤ k.1 → ∀ v : V, S.val W k.1 v = S.val W M v)
    (hne : ∃ v : V, S.val W (N - 1) v ≠ S.val W M v) :
    S.stabM W = N := by
  classical
  have hle : S.stabM W ≤ N := by
    refine Nat.find_min' (eventually_eq_limit S W) fun n hn v => ?_
    rw [limit_eq_of_cert S W hM v]
    by_cases hlt : n < M
    · exact hpre ⟨n, hlt⟩ hn v
    · exact val_eq_of_ge_cert S W hM (by omega) v
  have hge : N ≤ S.stabM W := by
    by_contra hlt
    have hle' : S.stabM W ≤ N - 1 := by omega
    rcases hne with ⟨v, hv⟩
    have hspec := Nat.find_spec (eventually_eq_limit S W) (N - 1) hle' v
    rw [limit_eq_of_cert S W hM v] at hspec
    exact hv hspec
  omega

/-- Exact hole count of a multi-clock system `S` relative to clock `K`. -/
noncomputable def holeCountM [Fintype V] (S : MSys V E C) (W : C → Clock) (K : Clock) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V => S.IsHole W K v).card

theorem isHole_iff_of_cert (S : MSys V E C) (W : C → Clock) (K : Clock) {M : ℕ}
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M) (v : V) :
    S.IsHole W K v ↔
      S.val W M v = true ∧ ∃ m : Fin M, K m.1 = true ∧ S.val W m.1 v = false := by
  unfold IsHole Provable
  rw [limit_eq_of_cert S W hM v]
  refine and_congr_right fun htrue => ?_
  push Not
  constructor
  · rintro ⟨m, hkm, hne⟩
    have hlt : m < M := by
      by_contra hge
      have hMm : M ≤ m := by omega
      have heq := val_eq_of_ge_cert S W hM hMm v
      rw [htrue] at heq
      exact hne heq
    exact ⟨⟨m, hlt⟩, hkm, Bool.eq_false_iff.mpr hne⟩
  · rintro ⟨⟨m, _⟩, hkm, hf⟩
    exact ⟨m, hkm, by simp [hf]⟩

theorem holeCountM_eq_of_cert [Fintype V] (S : MSys V E C) (W : C → Clock) (K : Clock) {M : ℕ}
    (hM : ∀ e : E, ¬ S.boxAt W e M ∨ S.lit W e M) :
    S.holeCountM W K =
      (Finset.univ.filter fun v : V =>
        S.val W M v = true ∧ ∃ m : Fin M, K m.1 = true ∧ S.val W m.1 v = false).card := by
  classical
  unfold holeCountM
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHole_iff_of_cert S W K hM v]

end MSys

/-! ### Helper constructors for 2-clock (`Bool`) systems and sound skip lattices -/

/-- Skip-clock `ω \ M` for a finite set `M : Finset (Fin 3)` of skipped levels. -/
def skipClock (M : Finset (Fin 3)) : Clock :=
  fun m => decide (∀ k ∈ M, m ≠ k.1)

/-- Bimodal clock family: `false ↦ fullClock`, `true ↦ skipClock M`. -/
def bimodalClock (M : Finset (Fin 3)) : Bool → Clock
  | false => fullClock
  | true => skipClock M

/-- Build an `MSys` over `Fin nv` from a list of `(src, tgt, a, b, clk)` edges. -/
def mkMSys {nv : ℕ} {C : Type*} (edges : List (Fin nv × Fin nv × Bool × Bool × C))
    (ν : Fin nv → Bool) : MSys (Fin nv) (Fin edges.length) C where
  src e := (edges.get e).1
  tgt e := (edges.get e).2.1
  a e := (edges.get e).2.2.1
  b e := (edges.get e).2.2.2.1
  clk e := (edges.get e).2.2.2.2
  ν := ν

/-- Sound hole-count context field on `Finset (Fin 3)` for a bimodal system. -/
noncomputable def soundHoleField {nv : ℕ} {E : Type*} [Fintype E]
    (S : MSys (Fin nv) E Bool) : Descent.ContextField (Finset (Fin 3)) ℤ :=
  fun M => (S.holeCountM (bimodalClock M) (skipClock M) : ℤ)

/-- Sound stabilization context field on `Finset (Fin 3)` for a bimodal system. -/
noncomputable def soundStabField {nv : ℕ} {E : Type*} [Fintype E]
    (S : MSys (Fin nv) E Bool) : Descent.ContextField (Finset (Fin 3)) ℤ :=
  fun M => (S.stabM (bimodalClock M) : ℤ)

/-! ### Witness 1: Vacuum Ignition (`M = ∅` vs `M = {0}`, i.e. `Con(T)`) -/

/-- 3-vertex bimodal Vacuum Ignition system:
- `x0 <-> Box0(x2)`
- `x1 <-> ~(~Box1(x2) & Box0(x1) & ~Box1(~x2))`
- `x2 <-> ~(~Box0(~x0) & Box1(~x0))` -/
def ignitionSys : MSys (Fin 3) (Fin 6) Bool :=
  mkMSys
    [ (0, 2, false, false, false),
      (1, 2, true,  false, true),
      (1, 1, false, false, false),
      (1, 2, true,  true,  true),
      (2, 0, true,  true,  false),
      (2, 0, false, true,  true) ]
    (fun | 0 => false | 1 => true | 2 => true)

theorem ignition_base_dead :
    ignitionSys.stabM (bimodalClock ∅) = 0 ∧
    ignitionSys.holeCountM (bimodalClock ∅) (skipClock ∅) = 0 ∧
    ignitionSys.limit (bimodalClock ∅) 0 = true := by
  have h1 : ∀ e, ¬ ignitionSys.boxAt (bimodalClock ∅) e 1 ∨
      ignitionSys.lit (bimodalClock ∅) e 1 := by decide
  refine ⟨MSys.stabM_eq_zero_of_cert _ _ h1 (by decide), ?_, ?_⟩
  · rw [MSys.holeCountM_eq_of_cert _ _ _ h1]; decide
  · rw [MSys.limit_eq_of_cert _ _ h1]; decide

/-- **Vacuum Ignition Theorem.** Skipping only level `0` on clock 1 (`Con(T)`)
wakes `ignitionSys` from a dead vacuum (`stab = 0`, `holes = 0`) into a 4-level
cascade with 2 holes and flips `limit 0` from `true` to `false`. -/
theorem ignition_conT_fires :
    ignitionSys.stabM (bimodalClock {0}) = 4 ∧
    ignitionSys.holeCountM (bimodalClock {0}) (skipClock {0}) = 2 ∧
    ignitionSys.limit (bimodalClock {0}) 0 = false := by
  have h4 : ∀ e, ¬ ignitionSys.boxAt (bimodalClock {0}) e 4 ∨
      ignitionSys.lit (bimodalClock {0}) e 4 := by decide
  refine ⟨MSys.stabM_eq_of_cert _ _ (N := 4) (M := 4) (by omega) h4 (by decide) (by decide), ?_, ?_⟩
  · rw [MSys.holeCountM_eq_of_cert _ _ _ h4]; decide
  · rw [MSys.limit_eq_of_cert _ _ h4]; decide

/-! ### Witness 2: 100% Sound Hole Catalysis (`D_holes1 = +3`) -/

/-- 3-vertex bimodal Sound Hole Catalysis system:
- `x0 <-> ~(~Box0(x1) & Box1(x1))`
- `x1 <-> ~Box0(~x2)`
- `x2 <-> ~(Box0(~x1) & Box0(x0))` -/
def catalysisSys : MSys (Fin 3) (Fin 5) Bool :=
  mkMSys
    [ (0, 1, true,  false, false),
      (0, 1, false, false, true),
      (1, 2, true,  true,  false),
      (2, 1, false, true,  false),
      (2, 0, false, false, false) ]
    (fun | 0 => true | 1 => false | 2 => true)

/-- **Sound Hole Catalysis (`D = +3`).** On `Finset (Fin 3)`, `M = ∅` has `0`
holes, `M = {0}` ignites `3` holes, `M = {1, 2}` has `0` holes, and combining
them (`M = {0, 1, 2}`) annihilates all `3` holes back to `0`. -/
theorem sound_hole_catalysis :
    soundHoleField catalysisSys ∅ = 0 ∧
    soundHoleField catalysisSys {0} = 3 ∧
    soundHoleField catalysisSys {1, 2} = 0 ∧
    soundHoleField catalysisSys {0, 1, 2} = 0 ∧
    Descent.defect (soundHoleField catalysisSys) {0} {1, 2} = 3 := by
  have hc0 : ∀ e, ¬ catalysisSys.boxAt (bimodalClock ∅) e 4 ∨
      catalysisSys.lit (bimodalClock ∅) e 4 := by decide
  have hcA : ∀ e, ¬ catalysisSys.boxAt (bimodalClock {0}) e 4 ∨
      catalysisSys.lit (bimodalClock {0}) e 4 := by decide
  have hcB : ∀ e, ¬ catalysisSys.boxAt (bimodalClock {1, 2}) e 4 ∨
      catalysisSys.lit (bimodalClock {1, 2}) e 4 := by decide
  have hcU : ∀ e, ¬ catalysisSys.boxAt (bimodalClock {0, 1, 2}) e 4 ∨
      catalysisSys.lit (bimodalClock {0, 1, 2}) e 4 := by decide
  have h0 : soundHoleField catalysisSys ∅ = 0 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hc0]; decide
  have hA : soundHoleField catalysisSys {0} = 3 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcA]; decide
  have hB : soundHoleField catalysisSys {1, 2} = 0 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcB]; decide
  have hU : soundHoleField catalysisSys {0, 1, 2} = 0 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcU]; decide
  refine ⟨h0, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({0} : Finset (Fin 3)) ⊓ {1, 2} = ∅ := by decide
  have hsup : ({0} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2} := by decide
  rw [hinf, hsup, h0, hA, hB, hU]
  norm_num

/-! ### Witness 3: 100% Sound Hole Rebound (`D_holes1 = -4`) -/

/-- 3-vertex bimodal Sound Hole Rebound system:
- `x0 <-> ~(Box1(~x1))`
- `x1 <-> ~(~Box1(~x2) & Box0(x2))`
- `x2 <-> ~(Box0(x1) & ~Box1(~x2))` -/
def reboundSys : MSys (Fin 3) (Fin 5) Bool :=
  mkMSys
    [ (0, 1, false, true,  true),
      (1, 2, true,  true,  true),
      (1, 2, false, false, false),
      (2, 1, false, false, false),
      (2, 2, true,  true,  true) ]
    (fun | 0 => true | 1 => true | 2 => true)

/-- **Sound Hole Rebound (`D = -4`).** Base has `3` holes; `{1}` and `{0, 2}`
each cut holes to `1`; combining both hole-killers (`{0, 1, 2}`) resurrects all
`3` holes. -/
theorem sound_hole_rebound :
    soundHoleField reboundSys ∅ = 3 ∧
    soundHoleField reboundSys {1} = 1 ∧
    soundHoleField reboundSys {0, 2} = 1 ∧
    soundHoleField reboundSys {0, 1, 2} = 3 ∧
    Descent.defect (soundHoleField reboundSys) {1} {0, 2} = -4 := by
  have hc0 : ∀ e, ¬ reboundSys.boxAt (bimodalClock ∅) e 5 ∨
      reboundSys.lit (bimodalClock ∅) e 5 := by decide
  have hcA : ∀ e, ¬ reboundSys.boxAt (bimodalClock {1}) e 5 ∨
      reboundSys.lit (bimodalClock {1}) e 5 := by decide
  have hcB : ∀ e, ¬ reboundSys.boxAt (bimodalClock {0, 2}) e 5 ∨
      reboundSys.lit (bimodalClock {0, 2}) e 5 := by decide
  have hcU : ∀ e, ¬ reboundSys.boxAt (bimodalClock {0, 1, 2}) e 5 ∨
      reboundSys.lit (bimodalClock {0, 1, 2}) e 5 := by decide
  have h0 : soundHoleField reboundSys ∅ = 3 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hc0]; decide
  have hA : soundHoleField reboundSys {1} = 1 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcA]; decide
  have hB : soundHoleField reboundSys {0, 2} = 1 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcB]; decide
  have hU : soundHoleField reboundSys {0, 1, 2} = 3 := by
    unfold soundHoleField; rw [MSys.holeCountM_eq_of_cert _ _ _ hcU]; decide
  refine ⟨h0, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({1} : Finset (Fin 3)) ⊓ {0, 2} = ∅ := by decide
  have hsup : ({1} : Finset (Fin 3)) ⊔ {0, 2} = {0, 1, 2} := by decide
  rw [hinf, hsup, h0, hA, hB, hU]
  norm_num

/-! ### Witness 4: 100% Sound Negative Stabilization Defect (`D_stab = -5`) -/

/-- 3-vertex bimodal Negative Stabilization Defect system:
- `x0 <-> ~(~Box1(~x1) & Box1(x0))`
- `x1 <-> Box0(~x1) & ~Box1(~x0)`
- `x2 <-> Box0(x0) & Box1(x1) & ~Box1(x0)` -/
def negStabSys : MSys (Fin 3) (Fin 7) Bool :=
  mkMSys
    [ (0, 1, true,  true,  true),
      (0, 0, false, false, true),
      (1, 1, false, true,  false),
      (1, 0, true,  true,  true),
      (2, 0, false, false, false),
      (2, 1, false, false, true),
      (2, 0, true,  false, true) ]
    (fun | 0 => true | 1 => false | 2 => false)

/-- **Arbitrary-Skip Negative Stabilization Defect (`D_stab = -5`).**
On `negStabSys` (3 vertices), `soundStabField` takes `(4, 3, 2, 6)` on the square
`({2}, {0, 2}, {1, 2}, {0, 1, 2})`, giving `Descent.defect = -5` and elapsed
stabilization `6`. Because `Finset (Fin 3)` allows skips at or above base
stabilization, this witness alone does not separate two clocks from one; see
`Parallaxis.Separations` for the single-clock negative controls and the valid
same-domain (`Finset (SoundVertSync S)`, `Finset (Fin s)`) and `activeChanges`
separations. -/
theorem sound_negative_stab_defect :
    soundStabField negStabSys {2} = 4 ∧
    soundStabField negStabSys {0, 2} = 3 ∧
    soundStabField negStabSys {1, 2} = 2 ∧
    soundStabField negStabSys {0, 1, 2} = 6 ∧
    Descent.defect (soundStabField negStabSys) {0, 2} {1, 2} = -5 := by
  have hI : soundStabField negStabSys {2} = 4 := by
    unfold soundStabField
    have hs : negStabSys.stabM (bimodalClock {2}) = 4 :=
      MSys.stabM_eq_of_cert _ _ (N := 4) (M := 4) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hA : soundStabField negStabSys {0, 2} = 3 := by
    unfold soundStabField
    have hs : negStabSys.stabM (bimodalClock {0, 2}) = 3 :=
      MSys.stabM_eq_of_cert _ _ (N := 3) (M := 3) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hB : soundStabField negStabSys {1, 2} = 2 := by
    unfold soundStabField
    have hs : negStabSys.stabM (bimodalClock {1, 2}) = 2 :=
      MSys.stabM_eq_of_cert _ _ (N := 2) (M := 2) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hU : soundStabField negStabSys {0, 1, 2} = 6 := by
    unfold soundStabField
    have hs : negStabSys.stabM (bimodalClock {0, 1, 2}) = 6 :=
      MSys.stabM_eq_of_cert _ _ (N := 6) (M := 6) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  refine ⟨hI, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2} := by decide
  have hsup : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2} := by decide
  rw [hinf, hsup, hI, hA, hB, hU]
  norm_num

/-! ### Witness 5: 1-Clock Finite-Clock Catalysis (`D_holes = +1`) -/

/-- 4-vertex single-clock system illustrating escape from single-clock rigidity
via a finite (unsound-yet-consistent) clock `W_{0,3} = {0, 1}`:
- `x0 <-> ~(Box(~x1) & ~Box(x2) & Box(x0) & ~Box(~x2))`
- `x1 <-> ~(True)`
- `x2 <-> Box(x1)`
- `x3 <-> ~(~Box(x0))` -/
def finiteCatSys : MSys (Fin 4) (Fin 6) Unit :=
  mkMSys
    [ (0, 1, false, true,  ()),
      (0, 2, true,  false, ()),
      (0, 0, false, false, ()),
      (0, 2, true,  true,  ()),
      (2, 1, false, false, ()),
      (3, 0, true,  false, ()) ]
    (fun | 0 => true | 1 => true | 2 => false | 3 => true)

/-- General axiom clock for any subset `A : Finset (Fin 4)` of `finiteCatSys`. -/
def finiteAxClock (A : Finset (Fin 4)) : Clock :=
  fun m => decide (∀ u ∈ A, finiteCatSys.valBase m u = true)

/-- Hole-count context field on `Finset (Fin 4)` for `finiteCatSys`. -/
noncomputable def finiteHoleField : Descent.ContextField (Finset (Fin 4)) ℤ :=
  fun A => (finiteCatSys.holeCount (finiteAxClock A) : ℤ)

/-- Helper to certify hole counts on a bounded clock `W` stopping past `N`. -/
theorem holeCount_eq_of_bounded_cert {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
    (S : MSys V E Unit) {W : Clock} {N : ℕ}
    (hW : ∀ m ≥ N, W m = false) :
    S.holeCount W =
      (Finset.univ.filter fun v : V =>
        S.valBase (MSys.ticks W N) v = true ∧
        ∃ m : Fin N, W m.1 = true ∧ S.val1 W m.1 v = false).card := by
  classical
  unfold MSys.holeCount
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, MSys.IsHole, MSys.Provable]
  rw [MSys.limit_freeze_of_bounded S hW v]
  refine and_congr_right fun _ => ?_
  push Not
  constructor
  · rintro ⟨m, hwm, hne⟩
    have hlt : m < N := by
      by_contra hge
      have hf := hW m (by omega)
      rw [hf] at hwm
      exact Bool.noConfusion hwm
    exact ⟨⟨m, hlt⟩, hwm, Bool.eq_false_iff.mpr hne⟩
  · rintro ⟨⟨m, _⟩, hwm, hf⟩
    exact ⟨m, hwm, by simpa [MSys.val1] using hf⟩

/-- **1-Clock Finite-Clock Catalysis (`D_holes = +1`).**
On `finiteCatSys`, `x0` is a true-in-limit hole, `x3` is a false-in-limit
anti-hole (`W_{3} = {0, 1, 2}`), and together `{0, 3}` remains GL-consistent
(`W_{0,3} = {0, 1}`), freezing at snapshot `2 < 3` and annihilating the hole:
`holes = (1, 1, 1, 0)` giving `Descent.defect = +1`. -/
theorem finite_clock_catalysis :
    finiteCatSys.limit (constClock fullClock) 0 = true ∧
    finiteCatSys.limit (constClock fullClock) 3 = false ∧
    (finiteAxClock {0, 3} 0 = true ∧ finiteAxClock {0, 3} 1 = true) ∧
    finiteHoleField ∅ = 1 ∧
    finiteHoleField {0} = 1 ∧
    finiteHoleField {3} = 1 ∧
    finiteHoleField {0, 3} = 0 ∧
    Descent.defect finiteHoleField {0} {3} = 1 := by
  have hb3 : ∀ e, ¬ finiteCatSys.boxAt (constClock fullClock) e 3 ∨
      finiteCatSys.lit (constClock fullClock) e 3 := by decide
  have hlim0 : finiteCatSys.limit (constClock fullClock) 0 = true := by
    rw [MSys.limit_eq_of_cert _ _ hb3]; decide
  have hlim3 : finiteCatSys.limit (constClock fullClock) 3 = false := by
    rw [MSys.limit_eq_of_cert _ _ hb3]; decide
  have h0_nat : finiteCatSys.holeCount fullClock = 1 := by
    have h := MSys.holeCountM_eq_of_cert finiteCatSys (constClock fullClock) fullClock hb3
    exact h.trans (by decide)
  have h0_eq : finiteHoleField ∅ = 1 := by
    unfold finiteHoleField
    have hce : finiteAxClock ∅ = fullClock := by funext m; simp [finiteAxClock, fullClock]
    rw [hce]
    exact_mod_cast h0_nat
  have hA_inf : MSys.IsInfinite (finiteAxClock {0}) := by
    intro N
    refine ⟨max N 3, le_max_left _ _, ?_⟩
    unfold finiteAxClock
    simp only [Finset.mem_singleton, forall_eq, decide_eq_true_iff]
    change finiteCatSys.val (constClock fullClock) (max N 3) 0 = true
    rw [MSys.val_eq_of_ge_cert _ _ hb3 (le_max_right _ _)]
    decide
  have hA_eq : finiteHoleField {0} = 1 := by
    unfold finiteHoleField
    rw [MSys.holeCount_eq_of_isInfinite finiteCatSys hA_inf]
    exact_mod_cast h0_nat
  have hB_bdd : ∀ m ≥ 3, finiteAxClock {3} m = false := by
    intro m hm
    unfold finiteAxClock
    simp only [Finset.mem_singleton, forall_eq, decide_eq_false_iff_not]
    change finiteCatSys.val (constClock fullClock) m 3 ≠ true
    rw [MSys.val_eq_of_ge_cert _ _ hb3 hm]
    decide
  have hB_eq : finiteHoleField {3} = 1 := by
    unfold finiteHoleField
    rw [holeCount_eq_of_bounded_cert finiteCatSys hB_bdd]
    decide
  have hU_bdd : ∀ m ≥ 3, finiteAxClock {0, 3} m = false := by
    intro m hm
    unfold finiteAxClock
    simp only [decide_eq_false_iff_not, not_forall]
    refine ⟨3, by simp, ?_⟩
    change finiteCatSys.val (constClock fullClock) m 3 ≠ true
    rw [MSys.val_eq_of_ge_cert _ _ hb3 hm]
    decide
  have hU_eq : finiteHoleField {0, 3} = 0 := by
    unfold finiteHoleField
    rw [holeCount_eq_of_bounded_cert finiteCatSys hU_bdd]
    decide
  refine ⟨hlim0, hlim3, ⟨by decide, by decide⟩, h0_eq, hA_eq, hB_eq, hU_eq, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({0} : Finset (Fin 4)) ⊓ {3} = ∅ := by decide
  have hsup : ({0} : Finset (Fin 4)) ⊔ {3} = {0, 3} := by decide
  rw [hinf, hsup, h0_eq, hA_eq, hB_eq, hU_eq]
  norm_num

end Parallaxis
