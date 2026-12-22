module

import Mathlib.Data.Fin.Basic

/-!
# Two-Variable Quantified Provability Language (`QFm`)

Pure syntax and natural-level GL truth semantics (`Holds`) for the two-variable
quotation-and-substitution language used to separate quantified provability from
finite propositional stabilization.
-/

@[expose] public section

namespace Parallaxis.Schism

mutual
/-- Terms of the two-variable quotation language (`0` = self-code, `1` = bound variable). -/
inductive QTm : Type where
  | var : Fin 2 → QTm
  | quote : QFm → QTm
  | sub : Fin 2 → QTm → QTm → QTm
  deriving DecidableEq

/-- Formulas of the two-variable quantified provability language. -/
inductive QFm : Type where
  | fls : QFm
  | imp : QFm → QFm → QFm
  | box : QTm → QFm
  | all : Fin 2 → QFm → QFm
  deriving DecidableEq
end

/-- Term substitution stopping at quotes (`QTm.subst i u t` substitutes `u` for `i` in `t`). -/
def QTm.subst (i : Fin 2) (u : QTm) : QTm → QTm
  | .var j => if j = i then u else .var j
  | .quote φ => .quote φ
  | .sub j t₁ t₂ => .sub j (QTm.subst i u t₁) (QTm.subst i u t₂)

/-- Formula substitution stopping at quotes and respecting `all` binding. -/
def QFm.subst (i : Fin 2) (u : QTm) : QFm → QFm
  | .fls => .fls
  | .imp φ ψ => .imp (QFm.subst i u φ) (QFm.subst i u ψ)
  | .box t => .box (QTm.subst i u t)
  | .all j φ => if j = i then .all j φ else .all j (QFm.subst i u φ)

/-- Evaluate quotation-and-substitution terms to formulas. -/
def QTm.eval : QTm → QFm
  | .var _ => .fls
  | .quote φ => φ
  | .sub i t u => QFm.subst i (.quote u.eval) t.eval

/-- Formula connective depth (invariant under term substitution). -/
def QFm.depth : QFm → ℕ
  | .fls => 0
  | .box _ => 0
  | .imp φ ψ => φ.depth + ψ.depth + 1
  | .all _ φ => φ.depth + 1

theorem QFm.depth_subst (i : Fin 2) (u : QTm) : ∀ φ : QFm, (QFm.subst i u φ).depth = φ.depth
  | .fls => rfl
  | .box _ => rfl
  | .imp φ ψ => by simp [QFm.subst, QFm.depth, depth_subst i u φ, depth_subst i u ψ]
  | .all j φ => by
    unfold QFm.subst
    split_ifs
    · rfl
    · simp [QFm.depth, depth_subst i u φ]

/-- Auxiliary evaluator at a fixed level `n`, given truth at all strictly earlier levels. -/
def HoldsAt (n : ℕ) (prev : ∀ m < n, QFm → Prop) (φ : QFm) : Prop :=
  match φ with
  | .fls => False
  | .imp φ₁ φ₂ => HoldsAt n prev φ₁ → HoldsAt n prev φ₂
  | .box t => ∀ m (hm : m < n), prev m hm t.eval
  | .all i ψ => ∀ η : QFm, HoldsAt n prev (QFm.subst i (.quote η) ψ)
termination_by φ.depth
decreasing_by
  all_goals simp only [QFm.depth, QFm.depth_subst]; omega

/-- Natural-level GL truth semantics for `QFm`. -/
def Holds (n : ℕ) (φ : QFm) : Prop :=
  HoldsAt n (fun m _ => Holds m) φ
termination_by n

end Parallaxis.Schism
