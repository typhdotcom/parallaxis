module

public import Parallaxis.Interval

/-!
# 2D Parallax: Finite Heyting–GL (`iGL`) Frames and Bimodal `(□_i, □_c)` Clocks

In 1D classical `parallaxis`, clocks live on the linear reflection ladder
`(ℕ, <)` and can differ only by which levels of the consistency ruler `□ⁿ⊥`
they skip: any two 1D clocks agreeing on every `□ⁿ⊥` are identical.

Lifting to **2D Heyting–GL frames** `(W, ≤, acc)` introduces an orthogonal
intuitionistic refinement order `≤` alongside the well-founded transitive
provability relation `acc`, giving the canonical bimodal observer pair:
- `□_i` (constructive clock): inspects every `acc`-accessible world;
- `□_c` (classical clock): inspects only `≤`-maximal (classical) `acc`-worlds.

This module proves four interlocking results:
1. **Bimodal `iGL` Soundness (`holds_mono`, `holds_boxI_imp_boxC`,
   `holds_boxC_dne`, `holds_boxC_lem`, `holds_loebI`, `holds_loebC`)**: every
   `HFrame` validates upward persistence, `□_i φ → □_c φ`, classical DNE/LEM
   under `□_c`, and Löb's axiom for both `□_i` and `□_c`.
2. **Exact Ruler-Lock Characterization (`hasRulerLock_iff_rankC_eq_rankI`)**:
   on any finite `HFrame`, `∀ w n, □_c^n ⊥ ↔ □_i^n ⊥` holds iff `rankC = rankI`
   at every world (sufficient condition: every `acc`-successor is matched in
   `rankI` by a maximal `acc`-successor).
3. **Ruler-Locked Spatial Parallax (`parallaxFrame5_rulerLock`,
   `rulerLocked_constructive_hole`, `rulerLocked_bimodal_ignition`)**: on the
   5-world frame `parallaxFrame5`, `□_i` and `□_c` have **zero 1D ruler lag**
   at every world and every `n : ℕ`, yet:
   - `¬¬□_i ⊥ → □_i ⊥` is `□_c`-provable at `t` and `□_i`-unprovable at `t`;
   - our 2-vertex self-referential `HSys` is dead/provable on `x₁` when
     synchronized (`□_0 = □_1 = □_c`), yet under ruler-locked `(□_i, □_c)`
     `x₀` becomes a purely constructive hole at `t` and `x₁` flips `True → False`.
4. **The 2D Interval Law Dichotomy (`flat_heyting_interval_law`,
   `flat_heyting_card_chainChanges_le_two`, `sawtooth_shatters_interval_law`)**:
   - On any **flat** (`acc`-preserving along `≤`) `HFrame`, every conjunctive
     `MSys` embedded into `HSys` obeys the exact **2-flip Interval Law** along
     every `acc`-chain.
   - Once `acc`-drop along `≤` is allowed—even while keeping **Exact Ruler Lock**
     at every world and every `n : ℕ`—for every `N : ℕ`, the single-vertex,
     single-edge **Gödel sentence** (`x₀ ↔ ¬□_i x₀`) flips **`N` times** along
     a single `acc`-chain in `sawtoothFrame N`.
-/

@[expose] public section

namespace Parallaxis.Heyting

/-! ### Finite Heyting–GL (`iGL`) Frames -/

/-- A Heyting–GL Kripke frame: `(W, le)` is the intuitionistic refinement
partial order, and `acc w u` means world `w` accesses strictly lower-rank
world `u` under provability `□`. -/
structure HFrame (W : Type*) where
  le : W → W → Prop
  acc : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  acc_trans : ∀ {x y z}, acc x y → acc y z → acc x z
  acc_wf : WellFounded (fun u w => acc w u)
  le_acc : ∀ {x y z}, le x y → acc y z → acc x z
  acc_le : ∀ {x y z}, acc x y → le y z → acc x z

namespace HFrame

variable {W : Type*} (F : HFrame W)

/-- Maximal (classical) worlds of the intuitionistic partial order. -/
def IsMax (w : W) : Prop :=
  ∀ u, F.le w u → u = w

/-- Classical accessibility: `acc` restricted to maximal (classical) worlds. -/
def accC (w u : W) : Prop :=
  F.acc w u ∧ F.IsMax u

/-- Clock-indexed accessibility: `false ↦ acc` (`□_i`), `true ↦ accC` (`□_c`). -/
def accOf (clk : Bool) (w u : W) : Prop :=
  if clk then F.accC w u else F.acc w u

theorem accOf_imp_acc {clk : Bool} {w u : W} (h : F.accOf clk w u) : F.acc w u := by
  cases clk
  · exact h
  · exact h.1

theorem acc_irrefl (w : W) : ¬ F.acc w w :=
  (WellFounded.irrefl F.acc_wf).irrefl w

theorem accC_trans {x y z : W} (hxy : F.accC x y) (hyz : F.accC y z) : F.accC x z :=
  ⟨F.acc_trans hxy.1 hyz.1, hyz.2⟩

theorem accC_wf : WellFounded (fun u w => F.accC w u) :=
  Subrelation.wf (fun h => h.1) F.acc_wf

theorem le_accC {x y z : W} (hxy : F.le x y) (hyz : F.accC y z) : F.accC x z :=
  ⟨F.le_acc hxy hyz.1, hyz.2⟩

theorem le_accOf {clk : Bool} {x y z : W} (hxy : F.le x y) (hyz : F.accOf clk y z) :
    F.accOf clk x z := by
  cases clk
  · exact F.le_acc hxy hyz
  · exact F.le_accC hxy hyz

theorem accOf_trans {clk : Bool} {x y z : W} (hxy : F.accOf clk x y) (hyz : F.accOf clk y z) :
    F.accOf clk x z := by
  cases clk
  · exact F.acc_trans hxy hyz
  · exact F.accC_trans hxy hyz

/-- A frame is **flat** (`acc`-preserving) when `≤`-extensions never drop
`acc`-successors. -/
def IsFlat : Prop :=
  ∀ {x y z : W}, F.le x y → F.acc x z → F.acc y z

end HFrame

/-! ### Bimodal Intuitionistic Modal Formulas (`HFm`) and `iGL` Soundness -/

/-- Closed bimodal intuitionistic modal formulas over `□_i` and `□_c`. -/
inductive HFm where
  | bot
  | top
  | and (φ ψ : HFm)
  | or (φ ψ : HFm)
  | imp (φ ψ : HFm)
  | boxI (φ : HFm)
  | boxC (φ : HFm)
  deriving DecidableEq

namespace HFm

/-- Intuitionistic negation `¬φ := φ → ⊥`. -/
def neg (φ : HFm) : HFm :=
  .imp φ .bot

/-- Iterated constructive consistency ruler `□_i^n ⊥`. -/
def iterBoxI : ℕ → HFm
  | 0 => .bot
  | n + 1 => .boxI (iterBoxI n)

/-- Iterated classical consistency ruler `□_c^n ⊥`. -/
def iterBoxC : ℕ → HFm
  | 0 => .bot
  | n + 1 => .boxC (iterBoxC n)

/-- Kripke forcing `w ⊩ φ` on a Heyting–GL frame `F`. -/
def Holds {W : Type*} (F : HFrame W) : W → HFm → Prop
  | _, .bot => False
  | _, .top => True
  | w, .and φ ψ => Holds F w φ ∧ Holds F w ψ
  | w, .or φ ψ => Holds F w φ ∨ Holds F w ψ
  | w, .imp φ ψ => ∀ w', F.le w w' → Holds F w' φ → Holds F w' ψ
  | w, .boxI φ => ∀ u, F.acc w u → Holds F u φ
  | w, .boxC φ => ∀ u, F.accC w u → Holds F u φ

/-- **Upward Persistence.** Forcing is monotone along `F.le` for every `HFm`. -/
theorem holds_mono {W : Type*} (F : HFrame W) {w w' : W} (hle : F.le w w') :
    ∀ {φ : HFm}, Holds F w φ → Holds F w' φ
  | .bot, h => h
  | .top, _ => trivial
  | .and _ _, ⟨h1, h2⟩ => ⟨holds_mono F hle h1, holds_mono F hle h2⟩
  | .or _ _, h => h.elim (fun h1 => Or.inl (holds_mono F hle h1))
      (fun h2 => Or.inr (holds_mono F hle h2))
  | .imp _ _, h => fun w'' hle' hφ => h w'' (F.le_trans hle hle') hφ
  | .boxI _, h => fun u hu => h u (F.le_acc hle hu)
  | .boxC _, h => fun u hu => h u (F.le_accC hle hu)

/-- Classical provability extends constructive provability: `□_i φ → □_c φ`. -/
theorem holds_boxI_imp_boxC {W : Type*} (F : HFrame W) (w : W) (φ : HFm) :
    Holds F w (.imp (.boxI φ) (.boxC φ)) :=
  fun _ _ h u hu => h u hu.1

/-- At maximal worlds, intuitionistic negation coincides with classical negation. -/
theorem holds_neg_of_isMax {W : Type*} (F : HFrame W) {u : W} (hmax : F.IsMax u) (φ : HFm) :
    Holds F u (.neg φ) ↔ ¬ Holds F u φ := by
  constructor
  · intro h hφ
    exact h u (F.le_refl u) hφ
  · intro h u' hle hφ
    rw [hmax u' hle] at hφ
    exact h hφ

/-- Classical ceiling: `□_c (¬¬φ → φ)` holds at every world of every `HFrame`. -/
theorem holds_boxC_dne {W : Type*} (F : HFrame W) (w : W) (φ : HFm) :
    Holds F w (.boxC (.imp (.neg (.neg φ)) φ)) := by
  intro u hu u' hle hnn
  have heq : u' = u := hu.2 u' hle
  subst heq
  rw [holds_neg_of_isMax F hu.2, holds_neg_of_isMax F hu.2] at hnn
  exact Classical.byContradiction hnn

/-- Classical ceiling: `□_c (φ ∨ ¬φ)` holds at every world of every `HFrame`. -/
theorem holds_boxC_lem {W : Type*} (F : HFrame W) (w : W) (φ : HFm) :
    Holds F w (.boxC (.or φ (.neg φ))) := by
  intro u hu
  by_cases h : Holds F u φ
  · exact Or.inl h
  · exact Or.inr ((holds_neg_of_isMax F hu.2 φ).mpr h)

/-- **Löb's Axiom for `□_i`**: `□_i (□_i φ → φ) → □_i φ` holds everywhere. -/
theorem holds_loebI {W : Type*} (F : HFrame W) (w : W) (φ : HFm) :
    Holds F w (.imp (.boxI (.imp (.boxI φ) φ)) (.boxI φ)) := by
  intro w' _ hbox u hu
  have hind : ∀ x : W, F.acc w' x → Holds F x φ := by
    intro x
    refine F.acc_wf.induction (C := fun x => F.acc w' x → Holds F x φ) x ?_
    intro y ih hy
    have hstep := hbox y hy y (F.le_refl y)
    exact hstep fun z hz => ih z hz (F.acc_trans hy hz)
  exact hind u hu

/-- **Löb's Axiom for `□_c`**: `□_c (□_c φ → φ) → □_c φ` holds everywhere. -/
theorem holds_loebC {W : Type*} (F : HFrame W) (w : W) (φ : HFm) :
    Holds F w (.imp (.boxC (.imp (.boxC φ) φ)) (.boxC φ)) := by
  intro w' _ hbox u hu
  have hind : ∀ x : W, F.accC w' x → Holds F x φ := by
    intro x
    refine F.accC_wf.induction (C := fun x => F.accC w' x → Holds F x φ) x ?_
    intro y ih hy
    have hstep := hbox y hy y (F.le_refl y)
    exact hstep fun z hz => ih z hz (F.accC_trans hy hz)
  exact hind u hu

theorem holds_iterBoxI_mono {W : Type*} (F : HFrame W) {m n : ℕ} (hmn : m ≤ n) :
    ∀ {w : W}, Holds F w (iterBoxI m) → Holds F w (iterBoxI n) := by
  induction m generalizing n with
  | zero =>
    intro _ h
    exact h.elim
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro w h u hu
      exact ih (Nat.le_of_succ_le_succ hmn) (h u hu)

theorem holds_iterBoxC_mono {W : Type*} (F : HFrame W) {m n : ℕ} (hmn : m ≤ n) :
    ∀ {w : W}, Holds F w (iterBoxC m) → Holds F w (iterBoxC n) := by
  induction m generalizing n with
  | zero =>
    intro _ h
    exact h.elim
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro w h u hu
      exact ih (Nat.le_of_succ_le_succ hmn) (h u hu)

theorem holds_iterBoxI_imp_iterBoxC {W : Type*} (F : HFrame W) :
    ∀ (n : ℕ) (w : W), Holds F w (iterBoxI n) → Holds F w (iterBoxC n)
  | 0, _, h => h
  | n + 1, _, h => fun u hu => holds_iterBoxI_imp_iterBoxC F n u (h u hu.1)

end HFm

/-! ### Exact Ruler-Lock Characterization -/

namespace HFrame

variable {W : Type*} (F : HFrame W)

/-- **Exact Ruler Lock**: `□_c` and `□_i` agree on the entire consistency ruler
`□ⁿ⊥` at every world and every `n : ℕ`. -/
def HasRulerLock : Prop :=
  ∀ (w : W) (n : ℕ), HFm.Holds F w (HFm.iterBoxC n) ↔ HFm.Holds F w (HFm.iterBoxI n)

theorem exists_iterBoxI [Fintype W] (w : W) : ∃ n, HFm.Holds F w (HFm.iterBoxI n) := by
  classical
  refine F.acc_wf.induction (C := fun x => ∃ n, HFm.Holds F x (HFm.iterBoxI n)) w ?_
  intro x ih
  let N := (Finset.univ.filter fun u => F.acc x u).sup
    (fun u => if h : F.acc x u then Nat.find (ih u h) else 0)
  refine ⟨N + 1, fun u hu => ?_⟩
  have hle : Nat.find (ih u hu) ≤ N := by
    have hmem : u ∈ Finset.univ.filter fun u => F.acc x u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hsup := Finset.le_sup (f := fun u => if h : F.acc x u then Nat.find (ih u h) else 0) hmem
    simpa [hu] using hsup
  exact HFm.holds_iterBoxI_mono F hle (Nat.find_spec (ih u hu))

theorem exists_iterBoxC [Fintype W] (w : W) : ∃ n, HFm.Holds F w (HFm.iterBoxC n) := by
  obtain ⟨n, hn⟩ := F.exists_iterBoxI w
  exact ⟨n, HFm.holds_iterBoxI_imp_iterBoxC F n w hn⟩

/-- Constructive GL rank (`□_i`-height): `Holds F w (iterBoxI n) ↔ rankI F w < n`. -/
noncomputable def rankI [Fintype W] (w : W) : ℕ := by
  classical
  exact Nat.find (F.exists_iterBoxI w) - 1

/-- Classical GL rank (`□_c`-height): `Holds F w (iterBoxC n) ↔ rankC F w < n`. -/
noncomputable def rankC [Fintype W] (w : W) : ℕ := by
  classical
  exact Nat.find (F.exists_iterBoxC w) - 1

theorem holds_iterBoxI_iff [Fintype W] (w : W) (n : ℕ) :
    HFm.Holds F w (HFm.iterBoxI n) ↔ F.rankI w < n := by
  classical
  unfold rankI
  have hpos : 0 < Nat.find (F.exists_iterBoxI w) := by
    by_contra h0
    have heq : Nat.find (F.exists_iterBoxI w) = 0 := by omega
    have hspec := Nat.find_spec (F.exists_iterBoxI w)
    rw [heq] at hspec
    exact hspec
  constructor
  · intro h
    have hle : Nat.find (F.exists_iterBoxI w) ≤ n := Nat.find_min' (F.exists_iterBoxI w) h
    omega
  · intro hlt
    exact HFm.holds_iterBoxI_mono F (by omega) (Nat.find_spec (F.exists_iterBoxI w))

theorem holds_iterBoxC_iff [Fintype W] (w : W) (n : ℕ) :
    HFm.Holds F w (HFm.iterBoxC n) ↔ F.rankC w < n := by
  classical
  unfold rankC
  have hpos : 0 < Nat.find (F.exists_iterBoxC w) := by
    by_contra h0
    have heq : Nat.find (F.exists_iterBoxC w) = 0 := by omega
    have hspec := Nat.find_spec (F.exists_iterBoxC w)
    rw [heq] at hspec
    exact hspec
  constructor
  · intro h
    have hle : Nat.find (F.exists_iterBoxC w) ≤ n := Nat.find_min' (F.exists_iterBoxC w) h
    omega
  · intro hlt
    exact HFm.holds_iterBoxC_mono F (by omega) (Nat.find_spec (F.exists_iterBoxC w))

theorem rankI_lt_of_acc [Fintype W] {w u : W} (h : F.acc w u) :
    F.rankI u < F.rankI w := by
  have h1 : HFm.Holds F w (HFm.iterBoxI (F.rankI w + 1)) :=
    (F.holds_iterBoxI_iff w _).mpr (Nat.lt_succ_self _)
  exact (F.holds_iterBoxI_iff u (F.rankI w)).mp (h1 u h)

/-- **Exact Ruler-Lock Characterization.**
On any finite `HFrame`, `□_c` and `□_i` agree on every `□ⁿ⊥` at every world
iff `rankC = rankI` at every world. -/
theorem hasRulerLock_iff_rankC_eq_rankI [Fintype W] :
    F.HasRulerLock ↔ ∀ w : W, F.rankC w = F.rankI w := by
  constructor
  · intro h w
    have h1 : F.rankC w < F.rankI w + 1 :=
      (F.holds_iterBoxC_iff w _).mp ((h w _).mpr ((F.holds_iterBoxI_iff w _).mpr (Nat.lt_succ_self _)))
    have h2 : F.rankI w < F.rankC w + 1 :=
      (F.holds_iterBoxI_iff w _).mp ((h w _).mp ((F.holds_iterBoxC_iff w _).mpr (Nat.lt_succ_self _)))
    omega
  · intro h w n
    rw [F.holds_iterBoxC_iff, F.holds_iterBoxI_iff, h w]

/-- **Sufficient Geometric Criterion for Exact Ruler Lock.**
If every `acc`-successor `u` of `w` is matched in rank by a maximal
`acc`-successor `u'` of `w`, then `F` has Exact Ruler Lock at every world and
every `n : ℕ`. -/
theorem hasRulerLock_of_max_rank_match [Fintype W]
    (hmatch : ∀ w u : W, F.acc w u → ∃ u' : W, F.accC w u' ∧ F.rankI u ≤ F.rankI u') :
    F.HasRulerLock := by
  intro w n
  induction n generalizing w with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · intro hc u hu
      obtain ⟨u', hu', hle⟩ := hmatch w u hu
      have hu'_i : HFm.Holds F u' (HFm.iterBoxI n) := (ih u').mp (hc u' hu')
      have hlt' : F.rankI u' < n := (F.holds_iterBoxI_iff u' n).mp hu'_i
      exact (F.holds_iterBoxI_iff u n).mpr (lt_of_le_of_lt hle hlt')
    · exact HFm.holds_iterBoxI_imp_iterBoxC F (n + 1) w

end HFrame

/-! ### Modalized Intuitionistic Multi-Clock Systems (`HSys`) and `MSys` Embedding -/

/-- Modalized intuitionistic equation body over vertices `V` and bimodal
clocks `Bool` (`false ↦ □_i`, `true ↦ □_c`). Every variable occurrence sits
strictly inside a `box`. -/
inductive HBody (V : Type*) where
  | bot
  | top
  | and (φ ψ : HBody V)
  | or (φ ψ : HBody V)
  | imp (φ ψ : HBody V)
  | box (clk : Bool) (negTgt : Bool) (tgt : V)

namespace HBody

def neg {V : Type*} (φ : HBody V) : HBody V :=
  .imp φ .bot

def mneg {V : Type*} (b : Bool) (φ : HBody V) : HBody V :=
  if b then .neg φ else φ

def conjL {V : Type*} : List (HBody V) → HBody V
  | [] => .top
  | φ :: rest => .and φ (conjL rest)

/-- Evaluate a modalized body at `w` (`F.le w₀ w`) given already-computed
truth values `sub` at all `acc`-strictly-lower worlds `u` (`F.acc w₀ u`). -/
def eval {W V : Type*} (F : HFrame W) {w₀ : W}
    (sub : ∀ u, F.acc w₀ u → V → Prop) :
    ∀ (w : W), F.le w₀ w → HBody V → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | w, hw, .and φ ψ => eval F sub w hw φ ∧ eval F sub w hw ψ
  | w, hw, .or φ ψ => eval F sub w hw φ ∨ eval F sub w hw ψ
  | w, hw, .imp φ ψ => ∀ w', (hle : F.le w w') →
      eval F sub w' (F.le_trans hw hle) φ → eval F sub w' (F.le_trans hw hle) ψ
  | w, hw, .box clk negTgt tgt =>
      ∀ u, (hu : F.accOf clk w u) →
        have hacc : F.acc w₀ u := F.le_acc hw (F.accOf_imp_acc hu)
        if negTgt then
          ∀ u', (hu' : F.le u u') → ¬ sub u' (F.acc_le hacc hu') tgt
        else
          sub u hacc tgt

theorem eval_congr {W V : Type*} (F : HFrame W) {w₀ w₁ w : W}
    {sub₀ : ∀ u, F.acc w₀ u → V → Prop} {sub₁ : ∀ u, F.acc w₁ u → V → Prop}
    (hagree : ∀ u (h0 : F.acc w₀ u) (h1 : F.acc w₁ u) v, sub₀ u h0 v ↔ sub₁ u h1 v)
    (hw₀ : F.le w₀ w) (hw₁ : F.le w₁ w) :
    ∀ (φ : HBody V), eval F sub₀ w hw₀ φ ↔ eval F sub₁ w hw₁ φ
  | .bot => Iff.rfl
  | .top => Iff.rfl
  | .and φ ψ => and_congr (eval_congr F hagree hw₀ hw₁ φ) (eval_congr F hagree hw₀ hw₁ ψ)
  | .or φ ψ => or_congr (eval_congr F hagree hw₀ hw₁ φ) (eval_congr F hagree hw₀ hw₁ ψ)
  | .imp φ ψ =>
    forall_congr' fun w' => forall_congr' fun hle =>
      imp_congr (eval_congr F hagree (F.le_trans hw₀ hle) (F.le_trans hw₁ hle) φ)
        (eval_congr F hagree (F.le_trans hw₀ hle) (F.le_trans hw₁ hle) ψ)
  | .box clk negTgt tgt =>
    forall_congr' fun u => forall_congr' fun hu => by
      cases negTgt
      · exact hagree u _ _ tgt
      · exact forall_congr' fun u' => forall_congr' fun hu' =>
          not_congr (hagree u' _ _ tgt)

theorem eval_mono {W V : Type*} (F : HFrame W) {w₀ w w' : W}
    (sub : ∀ u, F.acc w₀ u → V → Prop) (hw : F.le w₀ w) (hle : F.le w w') :
    ∀ {φ : HBody V}, eval F sub w hw φ → eval F sub w' (F.le_trans hw hle) φ
  | .bot, h => h
  | .top, _ => trivial
  | .and _ _, ⟨h1, h2⟩ => ⟨eval_mono F sub hw hle h1, eval_mono F sub hw hle h2⟩
  | .or _ _, h => h.elim (fun h1 => Or.inl (eval_mono F sub hw hle h1))
      (fun h2 => Or.inr (eval_mono F sub hw hle h2))
  | .imp _ _, h => fun w'' hle' hφ => h w'' (F.le_trans hle hle') hφ
  | .box _ _ _, h => fun u hu => h u (F.le_accOf hle hu)

end HBody

/-- A modalized intuitionistic bimodal self-referential system over `V`. -/
structure HSys (V : Type*) where
  eq : V → HBody V

namespace HSys

variable {W V : Type*}

/-- Unique semantic fixed point of `S : HSys V` on any Heyting–GL frame `F`,
defined by well-founded recursion on `F.acc_wf`. -/
def val (F : HFrame W) (S : HSys V) : W → V → Prop :=
  F.acc_wf.fix fun w₀ sub v => HBody.eval F sub w₀ (F.le_refl w₀) (S.eq v)

/-- Evaluate a body `φ` at world `w` against the global fixed point `S.val F`. -/
def evalAt (F : HFrame W) (S : HSys V) (w : W) : HBody V → Prop
  | .bot => False
  | .top => True
  | .and φ ψ => evalAt F S w φ ∧ evalAt F S w ψ
  | .or φ ψ => evalAt F S w φ ∨ evalAt F S w ψ
  | .imp φ ψ => ∀ w', F.le w w' → evalAt F S w' φ → evalAt F S w' ψ
  | .box clk negTgt tgt =>
      ∀ u, F.accOf clk w u →
        if negTgt then ∀ u', F.le u u' → ¬ val F S u' tgt else val F S u tgt

private theorem eval_eq_evalAt (F : HFrame W) (S : HSys V) {w₀ w : W} (hw : F.le w₀ w) :
    ∀ (φ : HBody V), HBody.eval F (fun u _ => val F S u) w hw φ ↔ evalAt F S w φ
  | .bot => Iff.rfl
  | .top => Iff.rfl
  | .and φ ψ => and_congr (eval_eq_evalAt F S hw φ) (eval_eq_evalAt F S hw ψ)
  | .or φ ψ => or_congr (eval_eq_evalAt F S hw φ) (eval_eq_evalAt F S hw ψ)
  | .imp φ ψ =>
    forall_congr' fun _w' => forall_congr' fun hle =>
      imp_congr (eval_eq_evalAt F S (F.le_trans hw hle) φ)
        (eval_eq_evalAt F S (F.le_trans hw hle) ψ)
  | .box _ _ _ => Iff.rfl

/-- **Fixed-Point Equation.** `S.val F w v` holds iff `S.eq v` holds at `w`
under `S.val F`. -/
theorem val_iff (F : HFrame W) (S : HSys V) (w : W) (v : V) :
    S.val F w v ↔ S.evalAt F w (S.eq v) := by
  have hfix : S.val F w v =
      HBody.eval F (fun u _ => S.val F u) w (F.le_refl w) (S.eq v) :=
    congrFun (F.acc_wf.fix_eq (fun w₀ sub v => HBody.eval F sub w₀ (F.le_refl w₀) (S.eq v)) w) v
  rw [hfix]
  exact eval_eq_evalAt F S (F.le_refl w) (S.eq v)

theorem evalAt_mono (F : HFrame W) (S : HSys V) {w w' : W} (hle : F.le w w') :
    ∀ {φ : HBody V}, S.evalAt F w φ → S.evalAt F w' φ
  | .bot, h => h
  | .top, _ => trivial
  | .and _ _, ⟨h1, h2⟩ => ⟨evalAt_mono F S hle h1, evalAt_mono F S hle h2⟩
  | .or _ _, h => h.elim (fun h1 => Or.inl (evalAt_mono F S hle h1))
      (fun h2 => Or.inr (evalAt_mono F S hle h2))
  | .imp _ _, h => fun w'' hle' hφ => h w'' (F.le_trans hle hle') hφ
  | .box _ _ _, h => fun u hu => h u (F.le_accOf hle hu)

/-- **Upward Persistence of `HSys` Fixed Points.** -/
theorem val_mono (F : HFrame W) (S : HSys V) {w w' : W} (hle : F.le w w') {v : V}
    (h : S.val F w v) : S.val F w' v :=
  (val_iff F S w' v).mpr (evalAt_mono F S hle ((val_iff F S w v).mp h))

theorem evalAt_conjL (F : HFrame W) (S : HSys V) (w : W) :
    ∀ (L : List (HBody V)), S.evalAt F w (HBody.conjL L) ↔ ∀ φ ∈ L, S.evalAt F w φ
  | [] => by simp [HBody.conjL, evalAt]
  | φ :: rest => by
    simp [HBody.conjL, evalAt, evalAt_conjL F S w rest]

end HSys

/-- Embed any conjunctive bimodal `MSys V E Bool` into `HSys V` using
intuitionistic negation and conjunction. -/
noncomputable def toHSys {V E : Type*} [Fintype E] [DecidableEq V]
    (S : MSys V E Bool) : HSys V where
  eq v :=
    HBody.mneg (S.ν v)
      (HBody.conjL
        (((Finset.univ.filter fun e : E => S.src e = v).toList).map fun e =>
          HBody.mneg (S.a e) (.box (S.clk e) (S.b e) (S.tgt e))))

/-! ### Crown Witness 1: 5-World Ruler-Locked Frame (`parallaxFrame5`) -/

/-- Worlds of the 5-world ruler-locked Heyting–GL frame:
top world `t`, constructive world `r ≤ a`, classical twin leaf `b`, bottom `c`. -/
inductive P5 where
  | t | r | a | b | c
  deriving DecidableEq

/-- Height coordinate on `P5` (strictly decreases along `acc`). -/
def P5.height : P5 → ℕ
  | .c => 0
  | .a => 0
  | .b => 1
  | .r => 1
  | .t => 2

def P5.le : P5 → P5 → Bool
  | w, u => decide (w = u ∨ (w = .r ∧ u = .a))

def P5.acc : P5 → P5 → Bool
  | .t, .r | .t, .a | .t, .b | .t, .c | .r, .c | .b, .c => true
  | _, _ => false

/-- The 5-world Ruler-Locked Heyting–GL frame `parallaxFrame5`. -/
def parallaxFrame5 : HFrame P5 where
  le w u := P5.le w u = true
  acc w u := P5.acc w u = true
  le_refl w := by cases w <;> decide
  le_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [P5.le]
  le_antisymm := by
    intro x y hxy hyx
    cases x <;> cases y <;> simp_all [P5.le]
  acc_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [P5.acc]
  acc_wf := by
    refine Subrelation.wf (r := InvImage (· < ·) P5.height) ?_ (InvImage.wf P5.height Nat.lt_wfRel.wf)
    intro u w h
    cases w <;> cases u <;> simp_all [P5.acc, P5.height, InvImage]
  le_acc := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [P5.le, P5.acc]
  acc_le := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [P5.le, P5.acc]

private theorem p5_isMax_iff (w : P5) : parallaxFrame5.IsMax w ↔ w ≠ .r := by
  constructor
  · intro hmax heq
    subst heq
    have h := hmax .a rfl
    exact absurd h (by decide)
  · intro hne u hle
    cases w <;> cases u <;> simp_all [parallaxFrame5, P5.le]

private theorem p5_holds_iterBoxI (w : P5) (n : ℕ) :
    HFm.Holds parallaxFrame5 w (HFm.iterBoxI n) ↔ w.height < n := by
  induction n generalizing w with
  | zero =>
    simp [HFm.iterBoxI, HFm.Holds]
  | succ n ih =>
    simp only [HFm.iterBoxI, HFm.Holds]
    constructor
    · intro h
      cases w with
      | c => simp [P5.height]
      | a => simp [P5.height]
      | b =>
        have hc := (ih .c).mp (h .c rfl)
        simp [P5.height] at hc ⊢; omega
      | r =>
        have hc := (ih .c).mp (h .c rfl)
        simp [P5.height] at hc ⊢; omega
      | t =>
        have hb := (ih .b).mp (h .b rfl)
        simp [P5.height] at hb ⊢; omega
    · intro hlt u hu
      apply (ih u).mpr
      cases w <;> cases u <;> simp_all [parallaxFrame5, P5.acc, P5.height] <;> omega

private theorem p5_holds_iterBoxC (w : P5) (n : ℕ) :
    HFm.Holds parallaxFrame5 w (HFm.iterBoxC n) ↔ w.height < n := by
  induction n generalizing w with
  | zero =>
    simp [HFm.iterBoxC, HFm.Holds]
  | succ n ih =>
    simp only [HFm.iterBoxC, HFm.Holds]
    constructor
    · intro h
      cases w with
      | c => simp [P5.height]
      | a => simp [P5.height]
      | b =>
        have hc := (ih .c).mp (h .c ⟨rfl, (p5_isMax_iff .c).mpr (by decide)⟩)
        simp [P5.height] at hc ⊢; omega
      | r =>
        have hc := (ih .c).mp (h .c ⟨rfl, (p5_isMax_iff .c).mpr (by decide)⟩)
        simp [P5.height] at hc ⊢; omega
      | t =>
        have hb := (ih .b).mp (h .b ⟨rfl, (p5_isMax_iff .b).mpr (by decide)⟩)
        simp [P5.height] at hb ⊢; omega
    · intro hlt u hu
      apply (ih u).mpr
      have hu1 := hu.1
      cases w <;> cases u <;> simp_all [parallaxFrame5, P5.acc, P5.height] <;> omega

/-- **Exact Ruler Lock on `parallaxFrame5`.** `□_c` and `□_i` agree identically
on every `□ⁿ⊥` at every world of `parallaxFrame5` (zero 1D ruler lag). -/
theorem parallaxFrame5_rulerLock : parallaxFrame5.HasRulerLock := by
  intro w n
  rw [p5_holds_iterBoxC, p5_holds_iterBoxI]

/-- The purely constructive hole formula `¬¬□_i ⊥ → □_i ⊥`. -/
def dneBoxIBot : HFm :=
  .imp (.neg (.neg (.boxI .bot))) (.boxI .bot)

/-- **Ruler-Locked Purely Constructive Hole.**
On `parallaxFrame5` (which has zero 1D ruler lag), `¬¬□_i ⊥ → □_i ⊥` is
`□_c`-provable at `t` (holds at every classical leaf `a, b, c`), yet fails at
the constructive world `r` and is `□_i`-unprovable at `t`. -/
theorem rulerLocked_constructive_hole :
    parallaxFrame5.HasRulerLock ∧
    HFm.Holds parallaxFrame5 .t (.boxC dneBoxIBot) ∧
    ¬ HFm.Holds parallaxFrame5 .r dneBoxIBot ∧
    ¬ HFm.Holds parallaxFrame5 .t (.boxI dneBoxIBot) := by
  have hr_fail : ¬ HFm.Holds parallaxFrame5 .r dneBoxIBot := by
    intro h
    have hnn : HFm.Holds parallaxFrame5 .r (.neg (.neg (.boxI .bot))) := by
      intro w' hle hn
      have ha : parallaxFrame5.le w' .a := by
        cases w' <;> simp_all [parallaxFrame5, P5.le]
      exact hn .a ha (fun u hu => by cases u <;> simp_all [parallaxFrame5, P5.acc])
    exact h .r (parallaxFrame5.le_refl .r) hnn .c rfl
  refine ⟨parallaxFrame5_rulerLock, HFm.holds_boxC_dne parallaxFrame5 .t (.boxI .bot),
    hr_fail, fun h => hr_fail (h .r rfl)⟩

/-- 2-vertex self-referential `HSys` parameterized by two clock indices
`clk0, clk1 : Bool`:
- `x₀ ↔ □_{clk0}(¬x₀) ∨ ¬□_{clk0}(¬x₀)`
- `x₁ ↔ □_{clk1}(x₀) → □_{clk0}(x₀)`. -/
def parallaxIgnitionHSys (clk0 clk1 : Bool) : HSys (Fin 2) where
  eq
    | 0 => .or (.box clk0 true 0) (.neg (.box clk0 true 0))
    | 1 => .imp (.box clk1 false 0) (.box clk0 false 0)

/-- **Ruler-Locked Bimodal Self-Referential Ignition.**
On `parallaxFrame5` (Exact Ruler Lock at every world and every `n : ℕ`):
1. **Synchronized classical family (`clk0 = clk1 = true`, i.e., `□_c` on both clocks)**:
   `x₁` holds at every world of `parallaxFrame5` (provable under both `□_c` and `□_i` at `t`).
2. **Desynchronized ruler-locked family (`clk0 = false, clk1 = true`, i.e., `□_i` vs `□_c`)**:
   - `x₀` is a **purely constructive hole at `t`**: `val t 0`, `□_c`-provable
     at `t`, yet `□_i`-unprovable at `t` (fails at `r`);
   - `x₁` at `t` **flips from `True` to `False`**. -/
theorem rulerLocked_bimodal_ignition :
    parallaxFrame5.HasRulerLock ∧
    (∀ w : P5, (parallaxIgnitionHSys true true).val parallaxFrame5 w 1) ∧
    (parallaxIgnitionHSys false true).val parallaxFrame5 .t 0 ∧
    (∀ u, parallaxFrame5.accC .t u → (parallaxIgnitionHSys false true).val parallaxFrame5 u 0) ∧
    ¬ (∀ u, parallaxFrame5.acc .t u → (parallaxIgnitionHSys false true).val parallaxFrame5 u 0) ∧
    ¬ (parallaxIgnitionHSys false true).val parallaxFrame5 .t 1 := by
  let Sbi := parallaxIgnitionHSys false true
  have hsync : ∀ w : P5, (parallaxIgnitionHSys true true).val parallaxFrame5 w 1 := by
    intro w
    rw [HSys.val_iff]
    intro w' _ hbox
    exact hbox
  have hbi_c0 : Sbi.val parallaxFrame5 .c 0 := by
    rw [HSys.val_iff]
    exact Or.inl fun u hu => by cases u <;> simp_all [parallaxFrame5, HFrame.accOf, P5.acc]
  have hbi_a0 : Sbi.val parallaxFrame5 .a 0 := by
    rw [HSys.val_iff]
    exact Or.inl fun u hu => by cases u <;> simp_all [parallaxFrame5, HFrame.accOf, P5.acc]
  have hbi_b0 : Sbi.val parallaxFrame5 .b 0 := by
    rw [HSys.val_iff]
    refine Or.inr fun w' hle hbox => ?_
    have heq : w' = .b := (p5_isMax_iff .b).mpr (by decide) w' hle
    subst heq
    exact hbox .c rfl .c (parallaxFrame5.le_refl .c) hbi_c0
  have hbi_t0 : Sbi.val parallaxFrame5 .t 0 := by
    rw [HSys.val_iff]
    refine Or.inr fun w' hle hbox => ?_
    have heq : w' = .t := (p5_isMax_iff .t).mpr (by decide) w' hle
    subst heq
    exact hbox .c rfl .c (parallaxFrame5.le_refl .c) hbi_c0
  have hbi_r0 : ¬ Sbi.val parallaxFrame5 .r 0 := by
    intro h
    rw [HSys.val_iff] at h
    rcases h with hbox | hneg
    · exact hbox .c rfl .c (parallaxFrame5.le_refl .c) hbi_c0
    · exact hneg .a rfl fun u hu => by
        cases u <;> simp_all [parallaxFrame5, HFrame.accOf, P5.acc]
  have hbi_boxC_t : ∀ u, parallaxFrame5.accC .t u → Sbi.val parallaxFrame5 u 0 := by
    intro u hu
    have hne : u ≠ .r := (p5_isMax_iff u).mp hu.2
    cases u with
    | c => exact hbi_c0
    | a => exact hbi_a0
    | b => exact hbi_b0
    | r => exact absurd rfl hne
    | t => exact absurd hu.1 (by simp [parallaxFrame5, P5.acc])
  have hbi_not_boxI_t : ¬ ∀ u, parallaxFrame5.acc .t u → Sbi.val parallaxFrame5 u 0 :=
    fun h => hbi_r0 (h .r rfl)
  have hbi_not_t1 : ¬ Sbi.val parallaxFrame5 .t 1 := by
    intro h
    rw [HSys.val_iff] at h
    exact hbi_not_boxI_t (h .t (parallaxFrame5.le_refl .t) hbi_boxC_t)
  exact ⟨parallaxFrame5_rulerLock, hsync, hbi_t0, hbi_boxC_t, hbi_not_boxI_t, hbi_not_t1⟩

/-! ### The 2D Interval Law Dichotomy: Flat Frames vs. Ruler-Locked Sawtooth -/

/-- Count of state changes of vertex `v` along a finite chain `c : Fin (N + 1) → W`. -/
noncomputable def chainChanges {W V : Type*} {N : ℕ} (F : HFrame W) (S : HSys V)
    (c : Fin (N + 1) → W) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin N =>
    (S.val F (c j.succ) v ↔ ¬ S.val F (c j.castSucc) v)).card

private theorem flat_box_const {W V : Type*} (F : HFrame W) (hflat : F.IsFlat)
    (S : HSys V) (clk negTgt : Bool) (tgt : V) {w w' : W} (hle : F.le w w') :
    S.evalAt F w (.box clk negTgt tgt) ↔ S.evalAt F w' (.box clk negTgt tgt) := by
  constructor
  · exact HSys.evalAt_mono F S hle
  · intro h u hu
    apply h u
    cases clk
    · exact hflat hle hu
    · exact ⟨hflat hle hu.1, hu.2⟩

private theorem flat_box_antitone {W V : Type*} {N : ℕ} (F : HFrame W) (S : HSys V)
    (clk negTgt : Bool) (tgt : V) (c : Fin (N + 1) → W)
    (hchain : ∀ j : Fin N, F.acc (c j.succ) (c j.castSucc))
    {i j : Fin (N + 1)} (hij : i.1 ≤ j.1)
    (hj : S.evalAt F (c j) (.box clk negTgt tgt)) :
    S.evalAt F (c i) (.box clk negTgt tgt) := by
  have hstep : ∀ k (hk : k < N + 1), i.1 ≤ k →
      S.evalAt F (c ⟨k, hk⟩) (.box clk negTgt tgt) →
      S.evalAt F (c i) (.box clk negTgt tgt) := by
    intro k
    induction k with
    | zero =>
      intro hk hle h0
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (by change i.1 = 0; omega)
      rwa [hi0]
    | succ k ih =>
      intro hk hle hsucc
      by_cases heq : i.1 = k + 1
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext heq
        rwa [hi]
      · apply ih (by omega) (by omega)
        intro u hu
        apply hsucc u
        have hacc := hchain ⟨k, by omega⟩
        cases clk
        · exact F.acc_trans hacc hu
        · exact ⟨F.acc_trans hacc hu.1, hu.2⟩
  exact hstep j.1 j.2 hij hj

/-- **Positive Half — Flat Heyting Interval Law.**
On any flat (`acc`-preserving along `≤`) `HFrame`, every conjunctive bimodal
`MSys` obeys the exact classical Interval Law along every finite `acc`-chain
`c : Fin (N + 1) → W`: each vertex holds on either an interval `[lo, hi)`
(when `ν v = false`) or its complement (when `ν v = true`). -/
theorem flat_heyting_interval_law {W V E : Type*} [Fintype E] [DecidableEq V] {N : ℕ}
    (F : HFrame W) (hflat : F.IsFlat) (S : MSys V E Bool)
    (c : Fin (N + 1) → W) (hchain : ∀ j : Fin N, F.acc (c j.succ) (c j.castSucc)) (v : V) :
    ∃ lo hi : ℕ, ∀ j : Fin (N + 1),
      (toHSys S).val F (c j) v ↔
        (if S.ν v then ¬ (lo ≤ j.1 ∧ j.1 < hi) else (lo ≤ j.1 ∧ j.1 < hi)) := by
  classical
  let posConj (w : W) : Prop :=
    ∀ e : E, S.src e = v → S.a e = false →
      (toHSys S).evalAt F w (.box (S.clk e) (S.b e) (S.tgt e))
  let negConj (w : W) : Prop :=
    ∀ e : E, S.src e = v → S.a e = true →
      ¬ (toHSys S).evalAt F w (.box (S.clk e) (S.b e) (S.tgt e))
  have hconj_const : ∀ {w w' : W}, F.le w w' →
      ((posConj w ∧ negConj w) ↔ (posConj w' ∧ negConj w')) := by
    intro w w' hle
    refine and_congr ?_ ?_
    · refine forall_congr' fun e => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      exact flat_box_const F hflat (toHSys S) (S.clk e) (S.b e) (S.tgt e) hle
    · refine forall_congr' fun e => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      exact not_congr (flat_box_const F hflat (toHSys S) (S.clk e) (S.b e) (S.tgt e) hle)
  have hraw : ∀ w : W,
      (toHSys S).evalAt F w
        (HBody.conjL
          (((Finset.univ.filter fun e : E => S.src e = v).toList).map fun e =>
            HBody.mneg (S.a e) (.box (S.clk e) (S.b e) (S.tgt e)))) ↔
      (posConj w ∧ negConj w) := by
    intro w
    rw [HSys.evalAt_conjL]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h
      refine ⟨fun e he ha => ?_, fun e he ha hbox => ?_⟩
      · simpa [HBody.mneg, ha] using h e he
      · have hn := h e he
        simp only [HBody.mneg, ha, ↓reduceIte, HBody.neg, HSys.evalAt] at hn
        exact hn w (F.le_refl w) hbox
    · rintro ⟨hp, hn⟩ e he
      cases ha : S.a e
      · exact hp e he ha
      · intro w' hle hbox
        exact hn e he ha ((flat_box_const F hflat (toHSys S) (S.clk e) (S.b e) (S.tgt e) hle).mpr hbox)
  have hval_iff : ∀ w : W,
      (toHSys S).val F w v ↔
        (if S.ν v then ¬ (posConj w ∧ negConj w) else (posConj w ∧ negConj w)) := by
    intro w
    rw [HSys.val_iff]
    cases hν : S.ν v
    · simpa [toHSys, HBody.mneg, hν] using hraw w
    · simp only [toHSys, HBody.mneg, hν, ↓reduceIte, HBody.neg, HSys.evalAt]
      constructor
      · intro h hpn
        exact h w (F.le_refl w) ((hraw w).mpr hpn)
      · intro h w' hle hraw'
        exact h ((hconj_const hle).mpr ((hraw w').mp hraw'))
  have hpos_anti : ∀ {i j : Fin (N + 1)}, i.1 ≤ j.1 → posConj (c j) → posConj (c i) :=
    fun hij hj e he ha => flat_box_antitone F (toHSys S) (S.clk e) (S.b e) (S.tgt e) c hchain hij
      (hj e he ha)
  have hneg_mono : ∀ {i j : Fin (N + 1)}, i.1 ≤ j.1 → negConj (c i) → negConj (c j) :=
    fun hij hi e he ha hbox => hi e he ha
      (flat_box_antitone F (toHSys S) (S.clk e) (S.b e) (S.tgt e) c hchain hij hbox)
  by_cases hne : ∃ j : ℕ, ∃ hj : j < N + 1, posConj (c ⟨j, hj⟩) ∧ negConj (c ⟨j, hj⟩)
  · let lo := Nat.find hne
    have hlo_spec : ∃ hlo : lo < N + 1, posConj (c ⟨lo, hlo⟩) ∧ negConj (c ⟨lo, hlo⟩) :=
      Nat.find_spec hne
    rcases hlo_spec with ⟨hlo_lt, hlo_pos, hlo_neg⟩
    by_cases hdie : ∃ j : ℕ, ∃ hj : j < N + 1, lo ≤ j ∧ ¬ posConj (c ⟨j, hj⟩)
    · let hi := Nat.find hdie
      rcases Nat.find_spec hdie with ⟨hhi_lt, _, hhi_npos⟩
      refine ⟨lo, hi, fun j => ?_⟩
      rw [hval_iff]
      have hiff : (posConj (c j) ∧ negConj (c j)) ↔ (lo ≤ j.1 ∧ j.1 < hi) := by
        constructor
        · rintro ⟨hp, hn⟩
          refine ⟨Nat.find_min' hne ⟨j.2, hp, hn⟩, ?_⟩
          by_contra hge
          have hle : hi ≤ j.1 := Nat.le_of_not_lt hge
          exact hhi_npos (hpos_anti (i := ⟨hi, hhi_lt⟩) (j := j) hle hp)
        · rintro ⟨hloj, hjhi⟩
          refine ⟨?_, hneg_mono (i := ⟨lo, hlo_lt⟩) (j := j) hloj hlo_neg⟩
          by_contra hnp
          exact Nat.find_min hdie hjhi ⟨j.2, hloj, hnp⟩
      cases S.ν v <;> simp [hiff]
    · refine ⟨lo, N + 1, fun j => ?_⟩
      rw [hval_iff]
      have hiff : (posConj (c j) ∧ negConj (c j)) ↔ (lo ≤ j.1 ∧ j.1 < N + 1) := by
        constructor
        · rintro ⟨hp, hn⟩
          exact ⟨Nat.find_min' hne ⟨j.2, hp, hn⟩, j.2⟩
        · rintro ⟨hloj, _⟩
          refine ⟨?_, hneg_mono (i := ⟨lo, hlo_lt⟩) (j := j) hloj hlo_neg⟩
          by_contra hnp
          exact hdie ⟨j.1, j.2, hloj, hnp⟩
      cases S.ν v <;> simp [hiff]
  · refine ⟨0, 0, fun j => ?_⟩
    rw [hval_iff]
    have hfalse : ¬ (posConj (c j) ∧ negConj (c j)) := fun h => hne ⟨j.1, j.2, h⟩
    cases S.ν v <;> simp [hfalse]

/-- **Flat Heyting 2-Flip Ceiling.**
On any flat `HFrame`, every vertex of any conjunctive bimodal `MSys` flips at
most twice along any finite `acc`-chain. -/
theorem flat_heyting_card_chainChanges_le_two {W V E : Type*} [Fintype E] [DecidableEq V] {N : ℕ}
    (F : HFrame W) (hflat : F.IsFlat) (S : MSys V E Bool)
    (c : Fin (N + 1) → W) (hchain : ∀ j : Fin N, F.acc (c j.succ) (c j.castSucc)) (v : V) :
    chainChanges F (toHSys S) c v ≤ 2 := by
  classical
  obtain ⟨lo, hi, hint⟩ := flat_heyting_interval_law F hflat S c hchain v
  unfold chainChanges
  let Sset := Finset.univ.filter fun j : Fin N =>
    ((toHSys S).val F (c j.succ) v ↔ ¬ (toHSys S).val F (c j.castSucc) v)
  have hsub : Sset.image (fun j : Fin N => j.1) ⊆ ({lo - 1, hi - 1} : Finset ℕ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    have hchg := hj.2
    rw [hint j.succ, hint j.castSucc] at hchg
    have hmem_chg :
        ((lo ≤ j.1 + 1 ∧ j.1 + 1 < hi) ↔ ¬ (lo ≤ j.1 ∧ j.1 < hi)) := by
      cases hν : S.ν v <;> simp only [hν, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] at hchg
      · exact hchg
      · tauto
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : lo ≤ j.1 ∧ j.1 < hi
    · have h2 : ¬ (lo ≤ j.1 + 1 ∧ j.1 + 1 < hi) := by tauto
      right; omega
    · have h2 : lo ≤ j.1 + 1 ∧ j.1 + 1 < hi := by tauto
      left; omega
  have hinj : Function.Injective (fun j : Fin N => j.1) := fun _ _ h => Fin.ext h
  calc Sset.card
      = (Sset.image (fun j : Fin N => j.1)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ({lo - 1, hi - 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-! ### Negative Half: Ruler-Locked Sawtooth Frame Shatters the 2-Flip Ceiling -/

/-- World tags for the ruler-locked sawtooth frame:
`r` = main `acc`-chain world at level `k`,
`a` = height-0 maximal leaf above `r_k` (for even `k ≥ 2`),
`b` = height-`k` classical maximal twin (for even `k ≥ 2`). -/
inductive SawtoothKind where
  | r | a | b
  deriving DecidableEq

/-- Worlds of the ruler-locked sawtooth frame of chain length `N + 1`. -/
structure SawtoothWorld (N : ℕ) where
  lvl : Fin (N + 1)
  kind : SawtoothKind
  valid : kind ≠ .r → 2 ≤ lvl.1 ∧ lvl.1 % 2 = 0
  deriving DecidableEq

/-- Main `acc`-chain `r_0, r_1, ..., r_N` in `SawtoothWorld N`. -/
def sawtoothR (N : ℕ) (k : Fin (N + 1)) : SawtoothWorld N :=
  ⟨k, .r, fun h => absurd rfl h⟩

/-- Ruler-locked sawtooth Heyting–GL frame of chain length `N + 1`. -/
def sawtoothFrame (N : ℕ) : HFrame (SawtoothWorld N) where
  le w u := w = u ∨ (w.lvl = u.lvl ∧ w.kind = .r ∧ u.kind = .a)
  acc w u := w.kind ≠ .a ∧ u.lvl.1 < w.lvl.1
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | ⟨hl1, hk1, hk2⟩) (rfl | ⟨hl2, hk3, hk4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hl2, hk3, hk4⟩
    · exact Or.inr ⟨hl1, hk1, hk2⟩
    · rw [hk2] at hk3; exact absurd hk3 (by decide)
  le_antisymm := by
    rintro x y (rfl | ⟨_, _, hk2⟩) (h | ⟨_, hk3, _⟩)
    · rfl
    · rfl
    · exact h.symm
    · rw [hk2] at hk3; exact absurd hk3 (by decide)
  acc_trans := fun hxy hyz => ⟨hxy.1, lt_trans hyz.2 hxy.2⟩
  acc_wf := Subrelation.wf (r := InvImage (· < ·) (fun w : SawtoothWorld N => w.lvl.1))
    (fun h => h.2) (InvImage.wf _ Nat.lt_wfRel.wf)
  le_acc := by
    rintro x y z (rfl | ⟨_, _, hk2⟩) hyz
    · exact hyz
    · exact absurd hk2 hyz.1
  acc_le := by
    rintro x y z ⟨hx, hlt⟩ (rfl | ⟨hl, _, _⟩)
    · exact ⟨hx, hlt⟩
    · exact ⟨hx, by rw [← hl]; exact hlt⟩

private theorem sawtooth_isMax_of_ne_r {N : ℕ} {w : SawtoothWorld N} (h : w.kind ≠ .r) :
    (sawtoothFrame N).IsMax w := by
  rintro u (rfl | ⟨_, hwr, _⟩)
  · rfl
  · exact absurd hwr h

private theorem sawtooth_isMax_r_of_odd_or_zero {N : ℕ} {k : Fin (N + 1)}
    (hk : k.1 < 2 ∨ k.1 % 2 = 1) :
    (sawtoothFrame N).IsMax (sawtoothR N k) := by
  rintro u (rfl | ⟨hl, _, hua⟩)
  · rfl
  · have hv := u.valid (by rw [hua]; decide)
    have hlv : k.1 = u.lvl.1 := congrArg Fin.val hl
    omega

private theorem sawtooth_holds_iterBoxI (N : ℕ) (w : SawtoothWorld N) (n : ℕ) :
    HFm.Holds (sawtoothFrame N) w (HFm.iterBoxI n) ↔
      (if w.kind = .a then 0 else w.lvl.1) < n := by
  induction n generalizing w with
  | zero => simp [HFm.iterBoxI, HFm.Holds]
  | succ n ih =>
    simp only [HFm.iterBoxI, HFm.Holds]
    constructor
    · intro h
      by_cases hka : w.kind = .a
      · simp [hka]
      · simp only [hka, ↓reduceIte]
        by_cases h0 : w.lvl.1 = 0
        · omega
        · have hw := w.lvl.2
          let prev : Fin (N + 1) := ⟨w.lvl.1 - 1, by omega⟩
          have hacc : (sawtoothFrame N).acc w (sawtoothR N prev) :=
            ⟨hka, by change w.lvl.1 - 1 < w.lvl.1; omega⟩
          have hp := (ih (sawtoothR N prev)).mp (h _ hacc)
          have hr_ne : (sawtoothR N prev).kind ≠ .a := by simp [sawtoothR]
          simp only [hr_ne, ↓reduceIte] at hp
          change w.lvl.1 - 1 < n at hp
          omega
    · intro hlt u hu
      apply (ih u).mpr
      have hne : w.kind ≠ .a := hu.1
      have hlt_u : u.lvl.1 < w.lvl.1 := hu.2
      simp only [hne, ↓reduceIte] at hlt
      split_ifs <;> omega

private theorem sawtooth_holds_iterBoxC (N : ℕ) (w : SawtoothWorld N) (n : ℕ) :
    HFm.Holds (sawtoothFrame N) w (HFm.iterBoxC n) ↔
      (if w.kind = .a then 0 else w.lvl.1) < n := by
  induction n generalizing w with
  | zero => simp [HFm.iterBoxC, HFm.Holds]
  | succ n ih =>
    simp only [HFm.iterBoxC, HFm.Holds]
    constructor
    · intro h
      by_cases hka : w.kind = .a
      · simp [hka]
      · simp only [hka, ↓reduceIte]
        by_cases h0 : w.lvl.1 = 0
        · omega
        · have hw := w.lvl.2
          let prev : Fin (N + 1) := ⟨w.lvl.1 - 1, by omega⟩
          by_cases hodd : prev.1 < 2 ∨ prev.1 % 2 = 1
          · have hacc : (sawtoothFrame N).accC w (sawtoothR N prev) :=
              ⟨⟨hka, by change w.lvl.1 - 1 < w.lvl.1; omega⟩,
                sawtooth_isMax_r_of_odd_or_zero hodd⟩
            have hp := (ih (sawtoothR N prev)).mp (h _ hacc)
            have hr_ne : (sawtoothR N prev).kind ≠ .a := by simp [sawtoothR]
            simp only [hr_ne, ↓reduceIte] at hp
            change w.lvl.1 - 1 < n at hp
            omega
          · have hev : 2 ≤ prev.1 ∧ prev.1 % 2 = 0 := by omega
            let bprev : SawtoothWorld N := ⟨prev, .b, fun _ => hev⟩
            have hacc : (sawtoothFrame N).accC w bprev :=
              ⟨⟨hka, by change w.lvl.1 - 1 < w.lvl.1; omega⟩,
                sawtooth_isMax_of_ne_r (by simp [bprev])⟩
            have hp := (ih bprev).mp (h bprev hacc)
            have hb_ne : bprev.kind ≠ .a := by simp [bprev]
            simp only [hb_ne, ↓reduceIte] at hp
            change w.lvl.1 - 1 < n at hp
            omega
    · intro hlt u hu
      apply (ih u).mpr
      have hne : w.kind ≠ .a := hu.1.1
      have hlt_u : u.lvl.1 < w.lvl.1 := hu.1.2
      simp only [hne, ↓reduceIte] at hlt
      split_ifs <;> omega

/-- **Exact Ruler Lock on `sawtoothFrame N`.** For every `N`, `sawtoothFrame N`
has zero 1D ruler lag (`□_c^n ⊥ ↔ □_i^n ⊥`) at every world and every `n : ℕ`. -/
theorem sawtoothFrame_rulerLock (N : ℕ) : (sawtoothFrame N).HasRulerLock := by
  intro w n
  rw [sawtooth_holds_iterBoxC, sawtooth_holds_iterBoxI]

/-- The 1-vertex, 1-edge, 1-clock Gödel sentence `x₀ ↔ ¬□_i x₀` as an `MSys`. -/
def goedelMSys : MSys Unit Unit Bool where
  src _ := ()
  tgt _ := ()
  a _ := true
  b _ := false
  clk _ := false
  ν _ := false

private theorem goedel_val_iff {W : Type*} (F : HFrame W) (w : W) :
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

/-- **Negative Half — Ruler-Locked Sawtooth Shatters the 2-Flip Interval Law.**
For every `N : ℕ`, `sawtoothFrame N`:
1. satisfies **Exact Ruler Lock** at every world and every `n : ℕ`,
2. has an `acc`-chain `sawtoothR N : Fin (N + 1) → SawtoothWorld N`,
3. evaluates the 1-vertex, 1-edge **Gödel sentence** `x₀ ↔ ¬□_i x₀` on the
   chain to `k.1 % 2 = 1`, yielding **`chainChanges = N`** flips (unboundedly
   exceeding the classical / flat-Heyting 2-flip ceiling). -/
theorem sawtooth_shatters_interval_law (N : ℕ) :
    (sawtoothFrame N).HasRulerLock ∧
    (∀ j : Fin N, (sawtoothFrame N).acc (sawtoothR N j.succ) (sawtoothR N j.castSucc)) ∧
    (∀ k : Fin (N + 1), (toHSys goedelMSys).val (sawtoothFrame N) (sawtoothR N k) () ↔
      k.1 % 2 = 1) ∧
    chainChanges (sawtoothFrame N) (toHSys goedelMSys) (sawtoothR N) () = N := by
  have hchain : ∀ j : Fin N,
      (sawtoothFrame N).acc (sawtoothR N j.succ) (sawtoothR N j.castSucc) :=
    fun j => ⟨by simp [sawtoothR], Nat.lt_succ_self j.1⟩
  have hr0_false :
      ¬ (toHSys goedelMSys).val (sawtoothFrame N) (sawtoothR N ⟨0, Nat.succ_pos N⟩) () := by
    rw [goedel_val_iff]
    intro h
    exact h _ ((sawtoothFrame N).le_refl _) fun u hu => by
      have hlt : u.lvl.1 < 0 := hu.2
      omega
  have hval : ∀ k : Fin (N + 1),
      (toHSys goedelMSys).val (sawtoothFrame N) (sawtoothR N k) () ↔ k.1 % 2 = 1 := by
    intro k
    rw [goedel_val_iff]
    by_cases hodd : k.1 % 2 = 1
    · simp only [hodd, iff_true]
      intro w' hle hbox
      have heq : w' = sawtoothR N k := sawtooth_isMax_r_of_odd_or_zero (Or.inr hodd) w' hle
      subst heq
      have hacc : (sawtoothFrame N).acc (sawtoothR N k) (sawtoothR N ⟨0, Nat.succ_pos N⟩) :=
        ⟨by simp [sawtoothR], by change 0 < k.1; omega⟩
      exact hr0_false (hbox _ hacc)
    · simp only [hodd, iff_false]
      intro hall
      by_cases h0 : k.1 = 0
      · exact hall (sawtoothR N k) ((sawtoothFrame N).le_refl _) fun u hu => by
          have : u.lvl.1 < k.1 := hu.2
          omega
      · have hev : 2 ≤ k.1 ∧ k.1 % 2 = 0 := by omega
        let ak : SawtoothWorld N := ⟨k, .a, fun _ => hev⟩
        have hle : (sawtoothFrame N).le (sawtoothR N k) ak :=
          Or.inr ⟨rfl, rfl, rfl⟩
        exact hall ak hle fun u hu => absurd rfl hu.1
  have hchanges : chainChanges (sawtoothFrame N) (toHSys goedelMSys) (sawtoothR N) () = N := by
    classical
    unfold chainChanges
    trans (Finset.univ : Finset (Fin N)).card
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hval j.succ, hval j.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc]
      constructor <;> omega
    · simp
  exact ⟨sawtoothFrame_rulerLock N, hchain, hval, hchanges⟩

end Parallaxis.Heyting
