module

public import Parallaxis.Basic

/-!
# Heyting–GL Frame and Modalized System Definitions

Pure definitions for finite Heyting–GL (`iGL`) frames `(W, ≤, acc)`, bimodal
intuitionistic formulas (`HFm`), exact ruler lock (`HasRulerLock`), modalized
intuitionistic systems (`HSys`), conjunctive `MSys` embedding (`toHSys`),
`acc`-chain flip counts (`chainChanges`), and the single-vertex Gödel sentence
(`goedelMSys`).
-/

@[expose] public section

namespace Parallaxis.Heyting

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

/-- A frame is **flat** (`acc`-preserving) when `≤`-extensions never drop
`acc`-successors. -/
def IsFlat : Prop :=
  ∀ {x y z : W}, F.le x y → F.acc x z → F.acc y z

end HFrame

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

end HFm

namespace HFrame

/-- **Exact Ruler Lock**: `□_c^n ⊥` and `□_i^n ⊥` agree at every world and
every level `n : ℕ`. -/
def HasRulerLock {W : Type*} (F : HFrame W) : Prop :=
  ∀ (w : W) (n : ℕ), HFm.Holds F w (HFm.iterBoxC n) ↔ HFm.Holds F w (HFm.iterBoxI n)

end HFrame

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

/-- Number of truth-value flips of vertex `v` along an `acc`-chain `c : Fin (N + 1) → W`. -/
noncomputable def chainChanges {W V : Type*} {N : ℕ} (F : HFrame W) (S : HSys V)
    (c : Fin (N + 1) → W) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin N =>
    (S.val F (c j.succ) v ↔ ¬ S.val F (c j.castSucc) v)).card

/-- The single-vertex, single-edge constructive Gödel sentence `x₀ ↔ ¬□_i x₀`. -/
def goedelMSys : MSys Unit Unit Bool where
  src _ := ()
  tgt _ := ()
  a _ := true
  b _ := false
  clk _ := false
  ν _ := false

end Parallaxis.Heyting
