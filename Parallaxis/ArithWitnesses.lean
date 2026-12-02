import Parallaxis.Arith
import Parallaxis.Separations

/-!
# Certified Arithmetical Witnesses: Vacuum Ignition, Gray Code, Catalysis & Rebound

Instantiating `Parallaxis.Arith` on the concrete bimodal witnesses from
`Parallaxis.Witnesses` and `Parallaxis.Separations`, we lift the combinatorial
two-clock phase-interference phenomena into real arithmetical sentences inside
any `halts`-sound well-formed extension `env` of `natEnv` proving `dneS`:

1. **`provable_con_imp_arithSol_iff`**: using `Incomplete.con_iff_real_neg_box`,
   provability of `Con T → arithSol S conBimodalAx T v` in `env` (i.e.,
   provability in `env + Con(T)`) matches `S.Provable (bimodalClock {0}) (skipClock {0}) v`.
2. **`arith_vacuum_ignition`**: on `ignitionSys`, synchronizing both clocks on
   `Pr_T` produces three provable true arithmetical sentences (`0` holes).
   Replacing clock 1 with `Pr_{T + Con(T)}` flips sentence `0` to **false** and
   ignites sentences `1` and `2` into **true sentences unprovable even in `env + Con(T)`**.
3. **`arith_grayCode_reflection`**: on `grayCodeSys` with `Pr_T` and `Pr_{T + Con(T)}`,
   the two arithmetical fixed-point solutions cycle through all four Boolean
   states across reflection levels `0..4`, strictly beating the single-clock
   active-change cap `3`.
4. **`arithHoleField_eq_soundHoleField`**, **`arith_sound_hole_catalysis`**
   (`Descent.defect = +3`), and **`arith_sound_hole_rebound`** (`Descent.defect = -4`):
   actual arithmetical hole counts (true in `env`, unprovable in `env + skipFormula M`)
   agree identically with `soundHoleField` and realize both signed `Descent` defects.
-/

open Incomplete Lean4Lean Obj

namespace Parallaxis.Arith

open Incomplete.Modal

/-! ### `Con T` bridge for `conBimodalAx` -/

/-- `conFormula`'s realization is provably equivalent to `Incomplete.Con T`. -/
theorem con_iff_real_conFormula (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (T : Tables) :
    Provable env (Con T ↔ₒ conFormula.real T (fun _ => falseS)) :=
  con_iff_real_neg_box env hwf hext T (fun _ => falseS)

/-- **Provability in `env + Con(T)`** (`env ⊢ Con T → arithSol S conBimodalAx T v`)
matches `S.Provable (bimodalClock {0}) (skipClock {0}) v`. -/
theorem provable_con_imp_arithSol_iff {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
    (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys V E Bool) (v : V) :
    Provable env (Obj.imp (Con T) (arithSol S conBimodalAx T v)) ↔
      S.Provable (bimodalClock {0}) (skipClock {0}) v := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have htyCon : Typing.HasType env [] (Con T) (.sort .zero) :=
    ConT this.hasNat this.ordered
  have htyF : Typing.HasType env [] (conFormula.real T (fun _ => falseS)) (.sort .zero) :=
    Modal.realTy' (env := env) (T := T) (fun _ => Obj.falseT) conFormula
  have htyX : Typing.HasType env [] (arithSol S conBimodalAx T v) (.sort .zero) :=
    Modal.realTy' (env := env) (T := T) (fun _ => Obj.falseT) (msol S conBimodalAx (ix v))
  have hiff := con_iff_real_conFormula env hwf hext T
  have h1 := Thm.iffE1 (env := env) htyCon htyF hiff
  have h2 := Thm.iffE2 (env := env) htyCon htyF hiff
  have heq_imp :
      (Modal.imp conFormula (msol S conBimodalAx (ix v))).real T (fun _ => falseS) =
        Obj.imp (conFormula.real T (fun _ => falseS)) (arithSol S conBimodalAx T v) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) htyX)]
    rfl
  have hbridge :
      Provable env (Obj.imp (Con T) (arithSol S conBimodalAx T v)) ↔
        Provable env ((Modal.imp conFormula (msol S conBimodalAx (ix v))).real T
          (fun _ => falseS)) := by
    rw [heq_imp]
    constructor
    · intro hp
      exact (imp_trans (env := env) htyF htyX h2 (Thm.ofProvable hp)).provable
    · intro hp
      exact (imp_trans (env := env) htyCon htyX h1 (Thm.ofProvable hp)).provable
  rw [hbridge]
  have hext' := arith_provable_ext_iff env hwf hext hT hdne hS S letterless_conBimodalAx true v
  have hclk1 : clockOfModal (conBimodalAx true) = skipClock {0} :=
    congrFun clockOfModal_conBimodalAx true
  rw [clockOfModal_conBimodalAx, hclk1] at hext'
  exact hext'

/-! ### Synchronized bimodal axiom family (`Pr_T` on both clocks) -/

/-- Synchronized bimodal clock-axiom family: `false ↦ ⊤`, `true ↦ ⊤`. -/
def syncBimodalAx : Bool → Modal :=
  fun _ => Modal.top

theorem letterless_syncBimodalAx : ∀ c : Bool, (syncBimodalAx c).Letterless :=
  fun _ => letterless_top

theorem clockOfModal_syncBimodalAx :
    (fun c => clockOfModal (syncBimodalAx c)) = bimodalClock ∅ := by
  funext c n
  cases c <;> rfl

/-! ### Crown Witness 1: Arithmetical Vacuum Ignition (`ignitionSys`) -/

private theorem ignition_sync_provable :
    ∀ v : Fin 3, ignitionSys.Provable (bimodalClock ∅) fullClock v := by
  have h1 : ∀ e, ¬ ignitionSys.boxAt (bimodalClock ∅) e 1 ∨
      ignitionSys.lit (bimodalClock ∅) e 1 := by decide
  intro v n _
  by_cases hn : n < 1
  · interval_cases n; revert v; decide
  · rw [MSys.val_eq_of_ge_cert _ _ h1 (by omega)]; revert v; decide

private theorem ignition_sync_limit :
    ∀ v : Fin 3, ignitionSys.limit (bimodalClock ∅) v = true := by
  have h1 : ∀ e, ¬ ignitionSys.boxAt (bimodalClock ∅) e 1 ∨
      ignitionSys.lit (bimodalClock ∅) e 1 := by decide
  intro v
  rw [MSys.limit_eq_of_cert _ _ h1]
  revert v; decide

private theorem ignition_conT_details :
    ignitionSys.limit (bimodalClock {0}) 0 = false ∧
    ignitionSys.IsHole (bimodalClock {0}) (skipClock {0}) 1 ∧
    ignitionSys.IsHole (bimodalClock {0}) (skipClock {0}) 2 := by
  have h4 : ∀ e, ¬ ignitionSys.boxAt (bimodalClock {0}) e 4 ∨
      ignitionSys.lit (bimodalClock {0}) e 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [MSys.limit_eq_of_cert _ _ h4]; decide
  · rw [MSys.isHole_iff_of_cert _ _ _ h4]; decide
  · rw [MSys.isHole_iff_of_cert _ _ _ h4]; decide

/-- **Arithmetical Vacuum Ignition.**
In any `halts`-sound well-formed extension `env` of `natEnv` proving `dneS`:
1. **Synchronized (`Pr_T` on both clocks)**: the three realized arithmetical
   sentences `arithSol ignitionSys syncBimodalAx T v` satisfy the fixed-point
   equations, and all three are **true** and **provable in `env`** (dead vacuum).
2. **Desynchronized by `Con(T)` (`Pr_T` alongside `Pr_{T + Con(T)}`)**: the three
   realized arithmetical sentences `arithSol ignitionSys conBimodalAx T v` satisfy
   the bimodal fixed-point equations, yet adding `Con(T)` to clock 1 flips
   sentence `0` to **false** and ignites sentences `1` and `2` into **true
   sentences unprovable even in `env + Con(T)`**. -/
theorem arith_vacuum_ignition (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) :
    (∀ v : Fin 3,
      Provable env (arithSol ignitionSys syncBimodalAx T v ↔ₒ
        (msent ignitionSys syncBimodalAx v).real T
          (realEnv (arithSol ignitionSys syncBimodalAx T) (fun _ => falseS))) ∧
      (msol ignitionSys syncBimodalAx (ix v)).tr env T ∧
      Provable env (arithSol ignitionSys syncBimodalAx T v)) ∧
    (∀ v : Fin 3,
      Provable env (arithSol ignitionSys conBimodalAx T v ↔ₒ
        (msent ignitionSys conBimodalAx v).real T
          (realEnv (arithSol ignitionSys conBimodalAx T) (fun _ => falseS)))) ∧
    ¬ (msol ignitionSys conBimodalAx (ix (0 : Fin 3))).tr env T ∧
    ((msol ignitionSys conBimodalAx (ix (1 : Fin 3))).tr env T ∧
      ¬ Provable env (Obj.imp (Con T) (arithSol ignitionSys conBimodalAx T 1))) ∧
    ((msol ignitionSys conBimodalAx (ix (2 : Fin 3))).tr env T ∧
      ¬ Provable env (Obj.imp (Con T) (arithSol ignitionSys conBimodalAx T 2))) := by
  obtain ⟨hlim0, hhole1, hhole2⟩ := ignition_conT_details
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨arith_satisfies_eqs env hwf hext hT hdne ignitionSys letterless_syncBimodalAx v,
      ?_, ?_⟩
    · rw [arith_tr_iff_limit env hwf hext hT hdne hS ignitionSys letterless_syncBimodalAx v,
        clockOfModal_syncBimodalAx]
      exact ignition_sync_limit v
    · rw [arith_provable_base_iff env hwf hext hT hdne hS ignitionSys letterless_syncBimodalAx v,
        clockOfModal_syncBimodalAx]
      exact ignition_sync_provable v
  · intro v
    exact arith_satisfies_eqs env hwf hext hT hdne ignitionSys letterless_conBimodalAx v
  · rw [arith_tr_iff_limit env hwf hext hT hdne hS ignitionSys letterless_conBimodalAx 0,
      clockOfModal_conBimodalAx, hlim0]
    exact Bool.false_ne_true
  · refine ⟨?_, ?_⟩
    · rw [arith_tr_iff_limit env hwf hext hT hdne hS ignitionSys letterless_conBimodalAx 1,
        clockOfModal_conBimodalAx]
      exact hhole1.1
    · rw [provable_con_imp_arithSol_iff env hwf hext hT hdne hS ignitionSys 1]
      exact hhole1.2
  · refine ⟨?_, ?_⟩
    · rw [arith_tr_iff_limit env hwf hext hT hdne hS ignitionSys letterless_conBimodalAx 2,
        clockOfModal_conBimodalAx]
      exact hhole2.1
    · rw [provable_con_imp_arithSol_iff env hwf hext hT hdne hS ignitionSys 2]
      exact hhole2.2

/-! ### Crown Witness 2: Arithmetical 2-Bit Gray Code (`grayCodeSys`) -/

private theorem grayCode_details :
    (∀ n : Fin 5,
      (grayCodeSys.val (bimodalClock {0}) n.1 0, grayCodeSys.val (bimodalClock {0}) n.1 1) =
        match n.1 with
        | 0 => (true, false)
        | 1 => (true, true)
        | 2 => (false, true)
        | 3 => (false, false)
        | _ => (true, false)) ∧
    grayCodeSys.IsHole (bimodalClock {0}) (skipClock {0}) 0 ∧
    grayCodeSys.limit (bimodalClock {0}) 1 = false := by
  have h4 : ∀ e, ¬ grayCodeSys.boxAt (bimodalClock {0}) e 4 ∨
      grayCodeSys.lit (bimodalClock {0}) e 4 := by decide
  refine ⟨by decide, ?_, ?_⟩
  · rw [MSys.isHole_iff_of_cert _ _ _ h4]; decide
  · rw [MSys.limit_eq_of_cert _ _ h4]; decide

/-- **Arithmetical 2-Bit Gray Code.**
For `grayCodeSys` with `Pr_T` and `Pr_{T + Con(T)}`, the two realized
arithmetical sentences satisfy their bimodal fixed-point equations in `env`,
their letterless GL reflection traces cycle through all four Boolean states
`(1,0) → (1,1) → (0,1) → (0,0) → (1,0)` across levels `0..4`, sentence `0` is
true in `env` yet unprovable even in `env + Con(T)`, and sentence `1` is false. -/
theorem arith_grayCode_reflection (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) :
    (∀ v : Fin 2,
      Provable env (arithSol grayCodeSys conBimodalAx T v ↔ₒ
        (msent grayCodeSys conBimodalAx v).real T
          (realEnv (arithSol grayCodeSys conBimodalAx T) (fun _ => falseS)))) ∧
    (∀ n : Fin 5,
      (Modal.lvl n.1 (msol grayCodeSys conBimodalAx (ix (0 : Fin 2))),
        Modal.lvl n.1 (msol grayCodeSys conBimodalAx (ix (1 : Fin 2)))) =
        match n.1 with
        | 0 => (true, false)
        | 1 => (true, true)
        | 2 => (false, true)
        | 3 => (false, false)
        | _ => (true, false)) ∧
    ((msol grayCodeSys conBimodalAx (ix (0 : Fin 2))).tr env T ∧
      ¬ Provable env (Obj.imp (Con T) (arithSol grayCodeSys conBimodalAx T 0))) ∧
    ¬ (msol grayCodeSys conBimodalAx (ix (1 : Fin 2))).tr env T := by
  obtain ⟨htrace, hhole0, hlim1⟩ := grayCode_details
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact arith_satisfies_eqs env hwf hext hT hdne grayCodeSys letterless_conBimodalAx v
  · intro n
    rw [lvl_msol grayCodeSys letterless_conBimodalAx n.1 0,
      lvl_msol grayCodeSys letterless_conBimodalAx n.1 1, clockOfModal_conBimodalAx]
    exact htrace n
  · refine ⟨?_, ?_⟩
    · rw [arith_tr_iff_limit env hwf hext hT hdne hS grayCodeSys letterless_conBimodalAx 0,
        clockOfModal_conBimodalAx]
      exact hhole0.1
    · rw [provable_con_imp_arithSol_iff env hwf hext hT hdne hS grayCodeSys 0]
      exact hhole0.2
  · rw [arith_tr_iff_limit env hwf hext hT hdne hS grayCodeSys letterless_conBimodalAx 1,
      clockOfModal_conBimodalAx, hlim1]
    exact Bool.false_ne_true

/-! ### Crown Witnesses 3 & 4: Arithmetical Hole Catalysis (`+3`) & Rebound (`-4`) -/

/-- Exact count of arithmetical holes of `(S, skipBimodalAx M)` in `env + skipFormula M`:
vertices whose realized arithmetical sentence is true in `env` yet unprovable
in `env + skipFormula M`. -/
noncomputable def arithHoleCount {nv : ℕ} {E : Type*} [Fintype E]
    (env : VEnv) (T : Tables) (S : MSys (Fin nv) E Bool) (M : Finset (Fin 3)) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin nv =>
    (msol S (skipBimodalAx M) (ix v)).tr env T ∧
    ¬ Provable env ((Modal.imp (skipFormula M) (msol S (skipBimodalAx M) (ix v))).real T
      (fun _ => falseS))).card

/-- Arithmetical hole-count context field on `Finset (Fin 3)`. -/
noncomputable def arithHoleField {nv : ℕ} {E : Type*} [Fintype E]
    (env : VEnv) (T : Tables) (S : MSys (Fin nv) E Bool) :
    Descent.ContextField (Finset (Fin 3)) ℤ :=
  fun M => (arithHoleCount env T S M : ℤ)

/-- **Exact Agreement of Arithmetical and Modal Hole Fields.** -/
theorem arithHoleField_eq_soundHoleField {nv : ℕ} {E : Type*} [Fintype E]
    (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys (Fin nv) E Bool) :
    arithHoleField env T S = soundHoleField S := by
  classical
  funext M
  unfold arithHoleField soundHoleField arithHoleCount MSys.holeCountM
  congr 1
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := arith_isHole_ext_iff env hwf hext hT hdne hS S (letterless_skipBimodalAx M) true v
  have hclk1 : clockOfModal (skipBimodalAx M true) = skipClock M :=
    congrFun (clockOfModal_skipBimodalAx M) true
  rw [clockOfModal_skipBimodalAx M, hclk1] at h
  exact h.symm

/-- **Arithmetical Sound Hole Catalysis (`Descent.defect = +3`).**
On `catalysisSys`, the arithmetical hole field takes `(0, 3, 0, 0)` on the
sound skip-axiom lattice `(∅, {0}, {1, 2}, {0, 1, 2})`, giving `Descent.defect = +3`. -/
theorem arith_sound_hole_catalysis (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) :
    arithHoleField env T catalysisSys ∅ = 0 ∧
    arithHoleField env T catalysisSys {0} = 3 ∧
    arithHoleField env T catalysisSys {1, 2} = 0 ∧
    arithHoleField env T catalysisSys {0, 1, 2} = 0 ∧
    Descent.defect (arithHoleField env T catalysisSys) {0} {1, 2} = 3 := by
  rw [arithHoleField_eq_soundHoleField env hwf hext hT hdne hS catalysisSys]
  exact sound_hole_catalysis

/-- **Arithmetical Sound Hole Rebound (`Descent.defect = -4`).**
On `reboundSys`, the arithmetical hole field takes `(3, 1, 1, 3)` on the
sound skip-axiom lattice `(∅, {1}, {0, 2}, {0, 1, 2})`, giving `Descent.defect = -4`. -/
theorem arith_sound_hole_rebound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) :
    arithHoleField env T reboundSys ∅ = 3 ∧
    arithHoleField env T reboundSys {1} = 1 ∧
    arithHoleField env T reboundSys {0, 2} = 1 ∧
    arithHoleField env T reboundSys {0, 1, 2} = 3 ∧
    Descent.defect (arithHoleField env T reboundSys) {1} {0, 2} = -4 := by
  rw [arithHoleField_eq_soundHoleField env hwf hext hT hdne hS reboundSys]
  exact sound_hole_rebound

end Parallaxis.Arith
