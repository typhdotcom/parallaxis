module

public import Parallaxis.Witnesses

/-!
# Common-Domain Separations and Single-Clock Negative Controls

This module pairs exact single-clock negative controls with valid,
same-domain, same-coordinate two-clock separations:

1. **Single-Clock Negative Control (`single_skip_negative_defect`)**: on arbitrary
   cofinite skip sets `Finset (Fin 3)`, even a 1-clock system (`singleSkipCtrl`)
   gives stabilization `(1, 2, 1, 4)` and `Descent.defect = -2 < 0`, because
   skipping `{0}` and `{1}` pulls the previously inactive skip `{2}` into the
   active window.
2. **Common-Domain Defect Separation A (`bimodal_soundVert_negative_defect`)**:
   on the lattice `Finset (SoundVertSync S)` of sound base-vertex axioms—the
   exact domain where 1-clock is proved `≥ 0` (`defect_stabField_nonneg`)—the
   4-vertex bimodal system `soundVertNegSys` (`s_sync = 3`) achieves
   `Descent.defect = -4 < 0`.
3. **Common-Domain Defect Separation B (`bimodal_belowBase_negative_defect`)**:
   on below-base skip sets `Finset (Fin s_sync)`—where 1-clock is an exact
   `Descent` valuation (`defect_belowBaseStabField_eq_zero`, defect `= 0`)—the
   3-vertex bimodal system `belowBaseNegSys` (`s_sync = 4`) achieves
   `Descent.defect = -9 < 0`.
4. **Elapsed-Time Negative Control (`chain_single_clock_elapsed_six`)**: on a 3-vertex
   single-clock chain (`s = 3`), promoting its own sound vertex `x2` (whose
   visibility is `skipClock {0, 1, 2}`) gives elapsed `stab = 6 > 3 + 1` with
   one clock (within the valid 1-clock ceilings `|V| + 1 + |M| = 7` and
   `2 * s = 6`), while intrinsic `activeChanges` stays `3 ≤ 3 + 1`.
5. **Schedule-Independent Active-Change Separation (`grayCode_beats_oneClock_activeChanges`)**:
   measured in `activeChanges`, *every* 1-clock system on `Fin 2` under *every*
   clock `W` satisfies `activeChanges ≤ 2 + 1 = 3` (`card_activeChanges_oneClock_le`),
   whereas the 2-vertex, 4-edge bimodal system `grayCodeSys` under `Con(T)`
   (`M = {0}`) cycles through all 4 Boolean states and hits `activeChanges = 4`,
   attaining the universal multi-clock ceiling `2 * |V| = 4`.
-/

@[expose] public section

namespace Parallaxis

/-! ### Negative Control: 1-Clock Negative Defect on Arbitrary Skip Sets -/

/-- Single-clock 3-vertex system (`x0 <-> ~Box(x0)`, `x1, x2` constant) whose
base stabilization is `1`. -/
def singleSkipCtrl : MSys (Fin 3) (Fin 1) Unit :=
  mkMSys [(0, 0, false, false, ())] (fun | 0 => true | _ => false)

/-- Elapsed stabilization field of `singleSkipCtrl` on arbitrary skip sets `Finset (Fin 3)`. -/
noncomputable def singleSkipField : Descent.ContextField (Finset (Fin 3)) ℤ :=
  fun M => (singleSkipCtrl.stabM (constClock (skipClock M)) : ℤ)

/-- **Arbitrary-Skip Negative Control.** Even a single-clock system produces a negative
stabilization defect (`-2`) on arbitrary cofinite skip sets `Finset (Fin 3)`. -/
theorem single_skip_negative_defect :
    singleSkipField {2} = 1 ∧
    singleSkipField {0, 2} = 2 ∧
    singleSkipField {1, 2} = 1 ∧
    singleSkipField {0, 1, 2} = 4 ∧
    Descent.defect singleSkipField {0, 2} {1, 2} = -2 := by
  have hI : singleSkipField {2} = 1 := by
    unfold singleSkipField
    have hs : singleSkipCtrl.stabM (constClock (skipClock {2})) = 1 :=
      MSys.stabM_eq_of_cert _ _ (N := 1) (M := 1) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hA : singleSkipField {0, 2} = 2 := by
    unfold singleSkipField
    have hs : singleSkipCtrl.stabM (constClock (skipClock {0, 2})) = 2 :=
      MSys.stabM_eq_of_cert _ _ (N := 2) (M := 2) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hB : singleSkipField {1, 2} = 1 := by
    unfold singleSkipField
    have hs : singleSkipCtrl.stabM (constClock (skipClock {1, 2})) = 1 :=
      MSys.stabM_eq_of_cert _ _ (N := 1) (M := 1) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hU : singleSkipField {0, 1, 2} = 4 := by
    unfold singleSkipField
    have hs : singleSkipCtrl.stabM (constClock (skipClock {0, 1, 2})) = 4 :=
      MSys.stabM_eq_of_cert _ _ (N := 4) (M := 4) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  refine ⟨hI, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2} := by decide
  have hsup : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2} := by decide
  rw [hinf, hsup, hI, hA, hB, hU]
  norm_num

/-! ### Common-Domain Defect Separation A: Sound Base-Vertex Axioms (`Finset (SoundVertSync S)`) -/

/-- Vertices of a bimodal system `S` that are true in the synchronized base limit
(`Box0 = Box1 = fullClock`). For single-clock systems this coincides with `SoundVert`. -/
abbrev SoundVertSync {V E : Type*} [Fintype E] [DecidableEq V] (S : MSys V E Bool) :=
  { u : V // S.limit (fun _ => fullClock) u = true }

/-- Visibility clock of a set `A` of synchronized-base sound axioms. -/
def syncAxiomClock {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (A : Finset (SoundVertSync S)) : Clock :=
  fun m => decide (∀ u ∈ A, S.val (fun _ => fullClock) m u.1 = true)

/-- Bimodal clock family `(fullClock, syncAxiomClock S A)`. -/
def bimodalAxiomClock {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (A : Finset (SoundVertSync S)) : Bool → Clock
  | false => fullClock
  | true => syncAxiomClock S A

/-- Stabilization time as a `Descent.ContextField` on `Finset (SoundVertSync S)`. -/
noncomputable def bimodalAxiomStabField {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
    (S : MSys V E Bool) : Descent.ContextField (Finset (SoundVertSync S)) ℤ :=
  fun A => (S.stabM (bimodalAxiomClock S A) : ℤ)

/-- 4-vertex bimodal system (`s_sync = 3`, `limit_sync = (1, 0, 1, 1)`) achieving
negative stabilization defect `-4` on its own sound base-vertex axiom lattice
`Finset (SoundVertSync soundVertNegSys)`. -/
def soundVertNegSys : MSys (Fin 4) (Fin 9) Bool :=
  mkMSys
    [ (3, 3, true,  false, true),
      (0, 0, true,  true,  false),
      (0, 1, false, true,  false),
      (0, 3, false, true,  true),
      (1, 3, true,  true,  false),
      (2, 3, true,  false, false),
      (3, 2, true,  true,  true),
      (2, 0, true,  true,  true),
      (1, 2, false, true,  true) ]
    (fun | 0 => true | _ => false)

theorem soundVertNegSys_sync_cert :
    ∀ e, ¬ soundVertNegSys.boxAt (fun _ => fullClock) e 3 ∨
      soundVertNegSys.lit (fun _ => fullClock) e 3 := by decide

theorem soundVertNegSys_sync_stab :
    soundVertNegSys.stabM (fun _ => fullClock) = 3 :=
  MSys.stabM_eq_of_cert _ _ (N := 3) (M := 3) (by omega)
    soundVertNegSys_sync_cert (by decide) (by decide)

theorem soundVertNegSys_lim0 : soundVertNegSys.limit (fun _ => fullClock) 0 = true := by
  rw [MSys.limit_eq_of_cert _ _ soundVertNegSys_sync_cert]; decide

theorem soundVertNegSys_lim2 : soundVertNegSys.limit (fun _ => fullClock) 2 = true := by
  rw [MSys.limit_eq_of_cert _ _ soundVertNegSys_sync_cert]; decide

theorem soundVertNegSys_lim3 : soundVertNegSys.limit (fun _ => fullClock) 3 = true := by
  rw [MSys.limit_eq_of_cert _ _ soundVertNegSys_sync_cert]; decide

def sv0 : SoundVertSync soundVertNegSys := ⟨0, soundVertNegSys_lim0⟩
def sv2 : SoundVertSync soundVertNegSys := ⟨2, soundVertNegSys_lim2⟩
def sv3 : SoundVertSync soundVertNegSys := ⟨3, soundVertNegSys_lim3⟩

private theorem soundVertNegSys_clk_I :
    syncAxiomClock soundVertNegSys {sv0} = skipClock {1, 2} := by
  funext m
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · have hge : 3 ≤ m := by omega
    have h1 : syncAxiomClock soundVertNegSys {sv0} m = true := by
      unfold syncAxiomClock
      simp only [Finset.mem_singleton, forall_eq, decide_eq_true_iff, sv0]
      rw [MSys.val_eq_of_ge_cert _ _ soundVertNegSys_sync_cert hge]; decide
    have h2 : skipClock {1, 2} m = true := by
      unfold skipClock; simp only [decide_eq_true_iff]; intro k _; have hk := k.2; omega
    rw [h1, h2]

private theorem soundVertNegSys_clk_A :
    syncAxiomClock soundVertNegSys {sv0, sv2} = skipClock {0, 1, 2} := by
  funext m
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · have hge : 3 ≤ m := by omega
    have h1 : syncAxiomClock soundVertNegSys {sv0, sv2} m = true := by
      unfold syncAxiomClock
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        decide_eq_true_iff, sv0, sv2]
      refine ⟨?_, ?_⟩ <;>
        (rw [MSys.val_eq_of_ge_cert _ _ soundVertNegSys_sync_cert hge]; decide)
    have h2 : skipClock {0, 1, 2} m = true := by
      unfold skipClock; simp only [decide_eq_true_iff]; intro k _; have hk := k.2; omega
    rw [h1, h2]

private theorem soundVertNegSys_clk_B :
    syncAxiomClock soundVertNegSys {sv0, sv3} = skipClock {0, 1, 2} := by
  funext m
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · have hge : 3 ≤ m := by omega
    have h1 : syncAxiomClock soundVertNegSys {sv0, sv3} m = true := by
      unfold syncAxiomClock
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        decide_eq_true_iff, sv0, sv3]
      refine ⟨?_, ?_⟩ <;>
        (rw [MSys.val_eq_of_ge_cert _ _ soundVertNegSys_sync_cert hge]; decide)
    have h2 : skipClock {0, 1, 2} m = true := by
      unfold skipClock; simp only [decide_eq_true_iff]; intro k _; have hk := k.2; omega
    rw [h1, h2]

private theorem soundVertNegSys_clk_U :
    syncAxiomClock soundVertNegSys {sv0, sv2, sv3} = skipClock {0, 1, 2} := by
  funext m
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · have hge : 3 ≤ m := by omega
    have h1 : syncAxiomClock soundVertNegSys {sv0, sv2, sv3} m = true := by
      unfold syncAxiomClock
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        decide_eq_true_iff, sv0, sv2, sv3]
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [MSys.val_eq_of_ge_cert _ _ soundVertNegSys_sync_cert hge]; decide)
    have h2 : skipClock {0, 1, 2} m = true := by
      unfold skipClock; simp only [decide_eq_true_iff]; intro k _; have hk := k.2; omega
    rw [h1, h2]

private theorem bimodalAxiomClock_eq_bimodalClock {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) (A : Finset (SoundVertSync S)) (M : Finset (Fin 3))
    (h : syncAxiomClock S A = skipClock M) :
    bimodalAxiomClock S A = bimodalClock M := by
  funext c
  cases c
  · rfl
  · exact h

/-- **Common-Domain Defect Separation A (`Finset (SoundVertSync S)`).**
On the exact sound-base-vertex axiom domain where 1-clock satisfies
`Descent.defect ≥ 0` (`MSys.defect_stabField_nonneg`), the bimodal system
`soundVertNegSys` has stabilization `(5, 1, 1, 1)` on `({sv0}, {sv0, sv2},
{sv0, sv3}, {sv0, sv2, sv3})`, giving `Descent.defect = -4 < 0`. -/
theorem bimodal_soundVert_negative_defect :
    bimodalAxiomStabField soundVertNegSys {sv0} = 5 ∧
    bimodalAxiomStabField soundVertNegSys {sv0, sv2} = 1 ∧
    bimodalAxiomStabField soundVertNegSys {sv0, sv3} = 1 ∧
    bimodalAxiomStabField soundVertNegSys {sv0, sv2, sv3} = 1 ∧
    Descent.defect (bimodalAxiomStabField soundVertNegSys) {sv0, sv2} {sv0, sv3} = -4 := by
  have hI : bimodalAxiomStabField soundVertNegSys {sv0} = 5 := by
    unfold bimodalAxiomStabField
    rw [bimodalAxiomClock_eq_bimodalClock _ _ _ soundVertNegSys_clk_I]
    have hs : soundVertNegSys.stabM (bimodalClock {1, 2}) = 5 :=
      MSys.stabM_eq_of_cert _ _ (N := 5) (M := 5) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have h1_all : soundVertNegSys.stabM (bimodalClock {0, 1, 2}) = 1 :=
    MSys.stabM_eq_of_cert _ _ (N := 1) (M := 4) (by omega) (by decide) (by decide) (by decide)
  have hA : bimodalAxiomStabField soundVertNegSys {sv0, sv2} = 1 := by
    unfold bimodalAxiomStabField
    rw [bimodalAxiomClock_eq_bimodalClock _ _ _ soundVertNegSys_clk_A]
    exact_mod_cast h1_all
  have hB : bimodalAxiomStabField soundVertNegSys {sv0, sv3} = 1 := by
    unfold bimodalAxiomStabField
    rw [bimodalAxiomClock_eq_bimodalClock _ _ _ soundVertNegSys_clk_B]
    exact_mod_cast h1_all
  have hU : bimodalAxiomStabField soundVertNegSys {sv0, sv2, sv3} = 1 := by
    unfold bimodalAxiomStabField
    rw [bimodalAxiomClock_eq_bimodalClock _ _ _ soundVertNegSys_clk_U]
    exact_mod_cast h1_all
  refine ⟨hI, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({sv0, sv2} : Finset (SoundVertSync soundVertNegSys)) ⊓ {sv0, sv3} = {sv0} := by
    ext ⟨u, hu⟩
    rw [Finset.mem_inter]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, sv0, sv2, sv3]
    fin_cases u <;> simp
  have hsup : ({sv0, sv2} : Finset (SoundVertSync soundVertNegSys)) ⊔ {sv0, sv3} =
      {sv0, sv2, sv3} := by
    ext ⟨u, hu⟩
    rw [Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, sv0, sv2, sv3]
    fin_cases u <;> simp
  rw [hinf, hsup, hI, hA, hB, hU]
  norm_num

/-! ### Common-Domain Defect Separation B: Below-Base Skip Sets (`Finset (Fin s_sync)`) -/

/-- Bimodal clock family skipping only levels in `M : Finset (Fin s)` strictly below `s`. -/
def belowBimodalClock {s : ℕ} (M : Finset (Fin s)) : Bool → Clock
  | false => fullClock
  | true => MSys.belowSkipClock M

/-- Stabilization field on below-base skip sets `Finset (Fin s)`. -/
noncomputable def belowBimodalStabField {nv s : ℕ} {E : Type*} [Fintype E]
    (S : MSys (Fin nv) E Bool) : Descent.ContextField (Finset (Fin s)) ℤ :=
  fun M => (S.stabM (belowBimodalClock M) : ℤ)

/-- 3-vertex bimodal system whose synchronized base stabilization is `s_sync = 4`. -/
def belowBaseNegSys : MSys (Fin 3) (Fin 8) Bool :=
  mkMSys
    [ (2, 1, true,  true,  true),
      (2, 1, true,  true,  false),
      (1, 1, false, true,  true),
      (0, 0, false, false, false),
      (0, 1, true,  false, true),
      (2, 0, true,  false, false),
      (1, 0, true,  false, true),
      (2, 2, false, false, true) ]
    (fun | 0 => true | 1 => false | 2 => true)

/-- **Common-Domain Defect Separation B (`Finset (Fin s_sync)`).**
`belowBaseNegSys` has synchronized base stabilization `s_sync = 4`. On the
strictly below-base skip lattice `Finset (Fin 4)`—where every 1-clock system
is an exact valuation (`MSys.defect_belowBaseStabField_eq_zero`, defect `= 0`)—
`belowBaseNegSys` takes `(6, 3, 2, 8)` on `({2, 3}, {0, 2, 3}, {1, 2, 3},
{0, 1, 2, 3})`, yielding `Descent.defect = -9 < 0`. -/
theorem bimodal_belowBase_negative_defect :
    belowBaseNegSys.stabM (fun _ => fullClock) = 4 ∧
    belowBimodalStabField (s := 4) belowBaseNegSys {2, 3} = 6 ∧
    belowBimodalStabField (s := 4) belowBaseNegSys {0, 2, 3} = 3 ∧
    belowBimodalStabField (s := 4) belowBaseNegSys {1, 2, 3} = 2 ∧
    belowBimodalStabField (s := 4) belowBaseNegSys {0, 1, 2, 3} = 8 ∧
    Descent.defect (belowBimodalStabField (s := 4) belowBaseNegSys) {0, 2, 3} {1, 2, 3} = -9 := by
  have hsync : belowBaseNegSys.stabM (fun _ => fullClock) = 4 :=
    MSys.stabM_eq_of_cert _ _ (N := 4) (M := 4) (by omega) (by decide) (by decide) (by decide)
  have hI : belowBimodalStabField (s := 4) belowBaseNegSys {2, 3} = 6 := by
    unfold belowBimodalStabField
    have hs : belowBaseNegSys.stabM (belowBimodalClock (s := 4) {2, 3}) = 6 :=
      MSys.stabM_eq_of_cert _ _ (N := 6) (M := 6) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hA : belowBimodalStabField (s := 4) belowBaseNegSys {0, 2, 3} = 3 := by
    unfold belowBimodalStabField
    have hs : belowBaseNegSys.stabM (belowBimodalClock (s := 4) {0, 2, 3}) = 3 :=
      MSys.stabM_eq_of_cert _ _ (N := 3) (M := 5) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hB : belowBimodalStabField (s := 4) belowBaseNegSys {1, 2, 3} = 2 := by
    unfold belowBimodalStabField
    have hs : belowBaseNegSys.stabM (belowBimodalClock (s := 4) {1, 2, 3}) = 2 :=
      MSys.stabM_eq_of_cert _ _ (N := 2) (M := 5) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  have hU : belowBimodalStabField (s := 4) belowBaseNegSys {0, 1, 2, 3} = 8 := by
    unfold belowBimodalStabField
    have hs : belowBaseNegSys.stabM (belowBimodalClock (s := 4) {0, 1, 2, 3}) = 8 :=
      MSys.stabM_eq_of_cert _ _ (N := 8) (M := 8) (by omega) (by decide) (by decide) (by decide)
    exact_mod_cast hs
  refine ⟨hsync, hI, hA, hB, hU, ?_⟩
  rw [Descent.defect_def]
  have hinf : ({0, 2, 3} : Finset (Fin 4)) ⊓ {1, 2, 3} = {2, 3} := by decide
  have hsup : ({0, 2, 3} : Finset (Fin 4)) ⊔ {1, 2, 3} = {0, 1, 2, 3} := by decide
  rw [hinf, hsup, hI, hA, hB, hU]
  norm_num

/-! ### Elapsed-Time Negative Control: Single-Clock Sound Chain Reaches Elapsed `stab = 6 > 3 + 1` -/

/-- 3-vertex single-clock chain with base trace `000, 100, 110, 111, ...` (`stab = 3`). -/
def chainCtrl : MSys (Fin 3) (Fin 3) Unit :=
  mkMSys
    [ (0, 0, false, false, ()),
      (1, 0, false, true,  ()),
      (2, 1, false, true,  ()) ]
    (fun _ => true)

theorem chainCtrl_base_cert :
    ∀ e, ¬ chainCtrl.boxAt (constClock fullClock) e 3 ∨
      chainCtrl.lit (constClock fullClock) e 3 := by decide

theorem chainCtrl_lim2 : chainCtrl.limit (constClock fullClock) 2 = true := by
  rw [MSys.limit_eq_of_cert _ _ chainCtrl_base_cert]; decide

/-- **Elapsed-Time Negative Control.** Promoting the sound base vertex `x2` of `chainCtrl`
to an axiom yields `skipClock {0, 1, 2}` and elapsed stabilization `6 > 3 + 1`
using a *single* clock (matching `stab_axiomClock_le`: `6 ≤ 2 * 3`), while its
intrinsic active state-change count remains `3 ≤ 3 + 1`. -/
theorem chain_single_clock_elapsed_six :
    chainCtrl.stab fullClock = 3 ∧
    (∀ m, chainCtrl.valBase m 2 = skipClock {0, 1, 2} m) ∧
    chainCtrl.stab (chainCtrl.axiomClock {⟨2, chainCtrl_lim2⟩}) = 6 ∧
    chainCtrl.activeChanges (constClock (skipClock {0, 1, 2})) 10 = 3 := by
  have hs0 : chainCtrl.stab fullClock = 3 := by
    change chainCtrl.stabM (constClock fullClock) = 3
    exact MSys.stabM_eq_of_cert _ _ (N := 3) (M := 3) (by omega)
      chainCtrl_base_cert (by decide) (by decide)
  have hvis : ∀ m, chainCtrl.valBase m 2 = skipClock {0, 1, 2} m := by
    intro m
    by_cases hm : m < 3
    · interval_cases m <;> decide
    · have hge : 3 ≤ m := by omega
      have h1 : chainCtrl.valBase m 2 = true := by
        unfold MSys.valBase MSys.val1
        rw [MSys.val_eq_of_ge_cert _ _ chainCtrl_base_cert hge]
        decide
      have h2 : skipClock {0, 1, 2} m = true := by
        unfold skipClock
        simp only [decide_eq_true_iff]
        intro k _
        have hk := k.2
        omega
      rw [h1, h2]
  have hclk : chainCtrl.axiomClock {⟨2, chainCtrl_lim2⟩} = skipClock {0, 1, 2} := by
    funext m
    unfold MSys.axiomClock
    simp only [Finset.mem_singleton, forall_eq]
    rw [hvis m]
    cases skipClock {0, 1, 2} m <;> rfl
  have hs6 : chainCtrl.stab (chainCtrl.axiomClock {⟨2, chainCtrl_lim2⟩}) = 6 := by
    rw [hclk]
    change chainCtrl.stabM (constClock (skipClock {0, 1, 2})) = 6
    exact MSys.stabM_eq_of_cert _ _ (N := 6) (M := 6) (by omega)
      (by decide) (by decide) (by decide)
  refine ⟨hs0, hvis, hs6, by decide⟩

/-! ### True Multi-Clock Separation: Schedule-Independent `activeChanges` -/

/-- 2-vertex, 4-edge bimodal Gray-code system:
- `x0 <-> ~(Box1(x1) & ~Box1(~x0))`
- `x1 <-> Box0(x0) & ~Box0(~x0)` -/
def grayCodeSys : MSys (Fin 2) (Fin 4) Bool :=
  mkMSys
    [ (0, 1, false, false, true),
      (0, 0, true,  true,  true),
      (1, 0, false, false, false),
      (1, 0, true,  true,  false) ]
    (fun | 0 => true | 1 => false)

/-- **Schedule-Independent Multi-Clock Separation.**
On `Fin 2`, *every* single-clock system under *every* clock `W` satisfies
`activeChanges ≤ 2 + 1 = 3` (`MSys.card_activeChanges_oneClock_le`), whereas
`grayCodeSys` under `bimodalClock {0}` (`Con(T)`) cycles through all four
Boolean states `(1,0) → (1,1) → (0,1) → (0,0) → (1,0)` and achieves
`activeChanges = 4 > 3`, attaining the universal multi-clock ceiling `2 * |V| = 4`. -/
theorem grayCode_beats_oneClock_activeChanges :
    grayCodeSys.stabM (bimodalClock {0}) = 4 ∧
    grayCodeSys.activeChanges (bimodalClock {0}) 4 = 4 ∧
    (∀ (E : Type) [Fintype E] (S : MSys (Fin 2) E Unit) (W : Clock) (N : ℕ),
      S.activeChanges (constClock W) N ≤ 3) := by
  refine ⟨MSys.stabM_eq_of_cert _ _ (N := 4) (M := 4) (by omega) (by decide) (by decide) (by decide),
    by decide, ?_⟩
  intro E _ S W N
  have h := S.card_activeChanges_oneClock_le W N
  simpa using h

end Parallaxis
