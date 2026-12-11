module

public import Parallaxis.Witnesses
public import Incomplete.Obj.Letterless
public import Incomplete.Obj.FixedPoint

/-!
# Multi-Clock GL-to-Arithmetic Realization Bridge

Every multi-clock self-referential system `S : MSys V E C` whose clocks are
defined by letterless modal axiom formulas `ax : C → Modal` (so `W c n = Modal.lvl n (ax c)`)
encodes directly into a modalized system of fixed-point equations in
`Incomplete.Modal`:

  `x_v ↔ ν_v ^^ ⋀_{src e = v} (a_e ^^ □(ax (clk e) → (x_{tgt e} ^^ b_e)))`.

Both the modal equations (`msent S ax`) and their de Jongh–Sambin solutions
(`msol S ax`, realized as `arithSol S ax T`) are **indexed by the clock-axiom
family `ax`**: changing `ax` re-solves a *different* sentence family (it does
not hold a fixed collection of sentences constant across stronger theories).

For example, taking `ax false = ⊤` and `ax true = ¬□⊥` (`Con(T)`) turns a
bimodal system on `bimodalClock {0}` into an explicit system of fixed-point
equations whose two provability predicates are `□(⊤ → ·)` and `□(¬□⊥ → ·)`.

Using `Incomplete.Modal.solve` (de Jongh–Sambin) and `Incomplete.Obj.Letterless`
(Solovay for letterless formulas), under the explicit hypotheses `env.WF`,
`natEnv ≤ env`, finite tables `TablesFor env T`, classical logic
`Provable env dneS`, and `HaltsSound env`, we obtain:
1. **`lvl_msol` & `lim_msol`**: the letterless modal solution `msol S ax`
   matches `S.val (clockOfModal ∘ ax)` at every modal level `n` (`Modal.lvl n`)
   and `S.limit (clockOfModal ∘ ax)` in the limit (`Modal.lim`).
2. **`arith_satisfies_eqs`**: the realized arithmetical sentences
   `arithSol S ax T v` provably satisfy the exact multi-clock fixed-point
   equations of `(S, ax)` in `env`.
3. **`arith_tr_iff_limit`**, **`arith_provable_base_iff`**,
   **`arith_provable_ext_iff`**, and **`arith_isHole_ext_iff`**:
   - Truth is `Incomplete.Modal.tr env T` (interpreting `□` as `Provable env`
     of its realization), which agrees with `S.limit (clockOfModal ∘ ax) v = true`.
   - Extended provability relative to `ax c` is represented by base-environment
     provability of the implication `(Modal.imp (ax c) (msol S ax (ix v))).real T _`.
   - `S.IsHole` agrees with `Modal.tr env T` plus non-provability of that
     implication in `env`.

Scope note: this bridge applies only to letterless clock formulas `ax : C → Modal`.
The non-stabilizing quantified parity schism in `Parallaxis.Schism` is a
separate level-semantic result on `QFm`; this bridge does not realize its
even/odd clocks or `parity` in arithmetic.
-/

@[expose] public section

open Incomplete Lean4Lean Obj

namespace Parallaxis.Arith

open Incomplete.Modal

/-! ### Modal helper combinators (letterless formulas & skip clocks) -/

/-- `¬X` or `X`. -/
def mneg (b : Bool) (X : Modal) : Modal :=
  if b then Modal.neg X else X

/-- Conjunction of a list of modal formulas. -/
def conjL : List Modal → Modal
  | [] => Modal.top
  | X :: L => Modal.and X (conjL L)

theorem lvl_mneg (k : ℕ) (b : Bool) (X : Modal) :
    Modal.lvl k (mneg b X) = (b ^^ Modal.lvl k X) := by
  cases b <;> simp [mneg, Modal.neg, Modal.lvl_imp]

theorem lvl_and (k : ℕ) (X Y : Modal) :
    Modal.lvl k (Modal.and X Y) = (Modal.lvl k X && Modal.lvl k Y) := by
  simp only [Modal.and, Modal.neg, Modal.lvl_imp, Modal.lvl_bot]
  cases Modal.lvl k X <;> cases Modal.lvl k Y <;> rfl

theorem lvl_conjL (k : ℕ) : ∀ L : List Modal, Modal.lvl k (conjL L) = L.all (Modal.lvl k)
  | [] => rfl
  | X :: L => by rw [conjL, lvl_and, lvl_conjL k L, List.all_cons]

theorem lvl_eq_of_iff {k : ℕ} {X Y : Modal} (h : Modal.lvl k (Modal.iff X Y) = true) :
    Modal.lvl k X = Modal.lvl k Y := by
  simp only [Modal.iff, lvl_and, Modal.lvl_imp] at h
  revert h
  cases Modal.lvl k X <;> cases Modal.lvl k Y <;> simp

theorem bind_mneg (s : ℕ → Modal) (b : Bool) (X : Modal) :
    Modal.bind s (mneg b X) = mneg b (Modal.bind s X) := by
  cases b <;> rfl

theorem bind_conjL (s : ℕ → Modal) :
    ∀ L : List Modal, Modal.bind s (conjL L) = conjL (L.map (Modal.bind s))
  | [] => rfl
  | X :: L => by
    show Modal.and (Modal.bind s X) (Modal.bind s (conjL L)) = _
    rw [bind_conjL s L]; rfl

theorem modalized_mneg {q : ℕ} {b : Bool} {X : Modal} (h : Modal.Modalized q X) :
    Modal.Modalized q (mneg b X) := by
  cases b
  · exact h
  · exact ⟨h, trivial⟩

theorem modalized_conjL {q : ℕ} :
    ∀ {L : List Modal}, (∀ X ∈ L, Modal.Modalized q X) → Modal.Modalized q (conjL L)
  | [], _ => ⟨trivial, trivial⟩
  | X :: _, h =>
    ⟨⟨h X (.head _), modalized_conjL fun Y hY => h Y (.tail _ hY), trivial⟩, trivial⟩

theorem occurs_mneg {q : ℕ} {b : Bool} {X : Modal} (h : Modal.Occurs q (mneg b X)) :
    Modal.Occurs q X := by
  cases b
  · exact h
  · exact h.elim id False.elim

theorem occurs_conjL {q : ℕ} :
    ∀ {L : List Modal}, Modal.Occurs q (conjL L) → ∃ X ∈ L, Modal.Occurs q X
  | [], h => by simp [conjL, Modal.top, Modal.neg, Modal.Occurs] at h
  | X :: L, h => by
    have h' : (Modal.Occurs q X ∨ Modal.Occurs q (conjL L) ∨ False) ∨ False := h
    rcases h' with (h' | h' | h') | h'
    · exact ⟨X, .head _, h'⟩
    · obtain ⟨Y, hY, h'⟩ := occurs_conjL h'
      exact ⟨Y, .tail _ hY, h'⟩
    · exact h'.elim
    · exact h'.elim

theorem letterless_iff {X Y : Modal} (hX : X.Letterless) (hY : Y.Letterless) :
    (Modal.iff X Y).Letterless :=
  ⟨⟨⟨hX, hY⟩, ⟨hY, hX⟩, trivial⟩, trivial⟩

theorem letterless_of_not_occurs : ∀ {A : Modal}, (∀ q, ¬ Modal.Occurs q A) → A.Letterless
  | .var n, h => h n rfl
  | .bot, _ => trivial
  | .imp _ _, h =>
    ⟨letterless_of_not_occurs fun q hq => h q (Or.inl hq),
      letterless_of_not_occurs fun q hq => h q (Or.inr hq)⟩
  | .box A, h => letterless_of_not_occurs (A := A) h

theorem not_occurs_of_letterless {q : ℕ} : ∀ {A : Modal}, A.Letterless → ¬ Modal.Occurs q A
  | .var _, h => h.elim
  | .bot, _ => id
  | .imp _ _, h => fun hq => hq.elim (not_occurs_of_letterless h.1) (not_occurs_of_letterless h.2)
  | .box A, h => not_occurs_of_letterless (A := A) h

theorem bind_letterless (s : ℕ → Modal) : ∀ {A : Modal}, A.Letterless → Modal.bind s A = A
  | .var _, h => h.elim
  | .bot, _ => rfl
  | .imp A B, h => by
    show Modal.imp (Modal.bind s A) (Modal.bind s B) = Modal.imp A B
    rw [bind_letterless s h.1, bind_letterless s h.2]
  | .box A, h => by
    show Modal.box (Modal.bind s A) = Modal.box A
    rw [bind_letterless s (A := A) h]

/-! ### Letterless clock formulas (`top`, `Con(T) = ¬□⊥`, and arbitrary finite skip sets) -/

/-- The GL visibility clock defined by a letterless modal formula `A`. -/
def clockOfModal (A : Modal) : Clock :=
  fun n => Modal.lvl n A

theorem letterless_top : Modal.top.Letterless :=
  ⟨trivial, trivial⟩

theorem clockOfModal_top : clockOfModal Modal.top = fullClock := by
  funext n; rfl

theorem letterless_boxBot : ∀ k : ℕ, (Modal.boxBot k).Letterless
  | 0 => trivial
  | k + 1 => letterless_boxBot k

theorem lvl_boxBot (n : ℕ) : ∀ k : ℕ, Modal.lvl n (Modal.boxBot k) = decide (n < k)
  | 0 => by simp [Modal.boxBot]
  | k + 1 => by
    show Modal.lvl n (Modal.box (Modal.boxBot k)) = decide (n < k + 1)
    rw [Modal.lvl_box]
    apply decide_eq_decide.mpr
    simp only [lvl_boxBot _ k, decide_eq_true_eq]
    constructor
    · intro h
      by_contra hge
      have hlt : k < n := by omega
      have := h k hlt
      omega
    · intro h m hm
      omega

/-- Consistency formula `Con(T) := ¬□⊥` in `Incomplete.Modal`. -/
def conFormula : Modal :=
  Modal.neg (Modal.boxBot 1)

theorem letterless_conFormula : conFormula.Letterless :=
  ⟨letterless_boxBot 1, trivial⟩

theorem lvl_conFormula (n : ℕ) : Modal.lvl n conFormula = decide (n ≠ 0) := by
  unfold conFormula
  simp only [Modal.neg, Modal.lvl_imp, Modal.lvl_bot, lvl_boxBot]
  cases n <;> rfl

/-- Bimodal clock-axiom family for `Con(T)`: `false ↦ ⊤`, `true ↦ ¬□⊥`. -/
def conBimodalAx : Bool → Modal
  | false => Modal.top
  | true => conFormula

theorem letterless_conBimodalAx : ∀ c : Bool, (conBimodalAx c).Letterless
  | false => letterless_top
  | true => letterless_conFormula

theorem clockOfModal_conBimodalAx :
    (fun c => clockOfModal (conBimodalAx c)) = bimodalClock {0} := by
  funext c n
  cases c
  · rfl
  · simp only [clockOfModal, conBimodalAx, bimodalClock, skipClock, lvl_conFormula,
      Finset.mem_singleton, forall_eq]
    rfl

/-- Letterless formula holding at exactly level `k`: `□^{k+1}⊥ ∧ ¬□^k⊥`. -/
def atLevelFormula (k : ℕ) : Modal :=
  Modal.and (Modal.boxBot (k + 1)) (Modal.neg (Modal.boxBot k))

theorem letterless_atLevelFormula (k : ℕ) : (atLevelFormula k).Letterless :=
  ⟨⟨letterless_boxBot (k + 1), ⟨letterless_boxBot k, trivial⟩, trivial⟩, trivial⟩

theorem lvl_atLevelFormula (n k : ℕ) :
    Modal.lvl n (atLevelFormula k) = decide (n = k) := by
  unfold atLevelFormula
  rw [lvl_and, Modal.neg, Modal.lvl_imp, Modal.lvl_bot, lvl_boxBot, lvl_boxBot]
  by_cases h : n = k
  · subst h; simp
  · by_cases hlt : n < k
    · have hlt' : n < k + 1 := by omega
      simp [h, hlt, hlt']
    · have hge : ¬ (n < k + 1) := by omega
      simp [h, hlt, hge]

/-- Letterless formula defining `belowSkipClock M` (`ω \ M`) for any finite skip
set `M : Finset (Fin k)`. -/
noncomputable def skipFormula {k : ℕ} (M : Finset (Fin k)) : Modal :=
  conjL (M.toList.map fun i => Modal.neg (atLevelFormula i.1))

theorem letterless_conjL : ∀ {L : List Modal}, (∀ A ∈ L, A.Letterless) → (conjL L).Letterless
  | [], _ => letterless_top
  | A :: _L, h =>
    ⟨⟨h A (.head _), letterless_conjL fun B hB => h B (.tail _ hB), trivial⟩, trivial⟩

theorem letterless_skipFormula {k : ℕ} (M : Finset (Fin k)) :
    (skipFormula M).Letterless := by
  apply letterless_conjL
  intro A hA
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
  exact ⟨letterless_atLevelFormula i.1, trivial⟩

theorem lvl_skipFormula {k : ℕ} (M : Finset (Fin k)) (n : ℕ) :
    Modal.lvl n (skipFormula M) = MSys.belowSkipClock M n := by
  unfold skipFormula MSys.belowSkipClock
  rw [lvl_conjL]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_toList, decide_eq_true_eq]
  refine forall₂_congr fun i _ => ?_
  simp only [Modal.neg, Modal.lvl_imp, Modal.lvl_bot, lvl_atLevelFormula]
  by_cases h : n = i.1 <;> simp [h]

/-- Bimodal clock-axiom family for any skip set `M : Finset (Fin 3)`. -/
noncomputable def skipBimodalAx (M : Finset (Fin 3)) : Bool → Modal
  | false => Modal.top
  | true => skipFormula M

theorem letterless_skipBimodalAx (M : Finset (Fin 3)) :
    ∀ c : Bool, (skipBimodalAx M c).Letterless
  | false => letterless_top
  | true => letterless_skipFormula M

theorem clockOfModal_skipBimodalAx (M : Finset (Fin 3)) :
    (fun c => clockOfModal (skipBimodalAx M c)) = bimodalClock M := by
  funext c n
  cases c
  · rfl
  · exact lvl_skipFormula M n

/-! ### Multi-clock de Jongh–Sambin compilation and arithmetical transfer -/

section Compile

variable {V E C : Type*} [Fintype E] [DecidableEq V] [Fintype V]

/-- Variable index of vertex `v : V`. -/
noncomputable def ix (v : V) : ℕ :=
  (Fintype.equivFin V v).1

omit [DecidableEq V] in
theorem ix_lt (v : V) : ix v < Fintype.card V :=
  (Fintype.equivFin V v).2

omit [DecidableEq V] in
theorem ix_symm {n : ℕ} (h : n < Fintype.card V) :
    ix ((Fintype.equivFin V).symm ⟨n, h⟩) = n := by
  simp [ix]

/-- Out-edges of vertex `v` as a list. -/
noncomputable def outEdges (S : MSys V E C) (v : V) : List E :=
  (Finset.univ.filter fun e => S.src e = v).toList

omit [Fintype V] in
theorem mem_outEdges (S : MSys V E C) {e : E} {v : V} :
    e ∈ outEdges S v ↔ S.src e = v := by
  simp [outEdges]

/-- The modal fixed-point equation of vertex `v` under clock-axiom formulas `ax : C → Modal`:
`ν_v ^^ ⋀_{src e = v} (a_e ^^ □(ax (clk e) → (x_{tgt e} ^^ b_e)))`. -/
noncomputable def msent (S : MSys V E C) (ax : C → Modal) (v : V) : Modal :=
  mneg (S.ν v) (conjL ((outEdges S v).map fun e =>
    mneg (S.a e) (Modal.box (Modal.imp (ax (S.clk e)) (mneg (S.b e) (Modal.var (ix (S.tgt e))))))))

/-- System of modal equations indexed by `n < |V|`. -/
noncomputable def mtoModal (S : MSys V E C) (ax : C → Modal) (n : ℕ) : Modal :=
  if h : n < Fintype.card V then msent S ax ((Fintype.equivFin V).symm ⟨n, h⟩) else Modal.var n

/-- Variable list `0, ..., |V| - 1`. -/
def mvars (_S : MSys V E C) : List ℕ :=
  List.range (Fintype.card V)

/-- The de Jongh–Sambin letterless modal solution of `(S, ax)`. -/
noncomputable def msol (S : MSys V E C) (ax : C → Modal) : ℕ → Modal :=
  Modal.solve (mvars S) (mtoModal S ax)

/-- Arithmetical environment mapping variable `ix v` to `Sv v`. -/
noncomputable def realEnv (Sv : V → VExpr) (σ : ℕ → VExpr) (n : ℕ) : VExpr :=
  if h : n < Fintype.card V then Sv ((Fintype.equivFin V).symm ⟨n, h⟩) else σ n

omit [Fintype E] [DecidableEq V] in
theorem ix_mem (S : MSys V E C) (v : V) : ix v ∈ mvars S :=
  List.mem_range.2 (ix_lt v)

theorem mtoModal_ix (S : MSys V E C) (ax : C → Modal) (v : V) :
    mtoModal S ax (ix v) = msent S ax v := by
  simp [mtoModal, ix]

omit [DecidableEq V] in
theorem realEnv_ix (Sv : V → VExpr) (σ : ℕ → VExpr) (v : V) :
    realEnv Sv σ (ix v) = Sv v := by
  simp [realEnv, ix]

theorem modalized_msent (S : MSys V E C) (ax : C → Modal) (q : ℕ) (v : V) :
    Modal.Modalized q (msent S ax v) :=
  modalized_mneg (modalized_conjL fun X hX => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hX
    exact modalized_mneg trivial)

theorem occurs_msent (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless)
    {q : ℕ} {v : V} (h : Modal.Occurs q (msent S ax v)) : ∃ w : V, q = ix w := by
  obtain ⟨X, hX, h⟩ := occurs_conjL (occurs_mneg h)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hX
  have h1 : Modal.Occurs q (Modal.imp (ax (S.clk e)) (mneg (S.b e) (Modal.var (ix (S.tgt e))))) :=
    occurs_mneg
      (X := Modal.box (Modal.imp (ax (S.clk e)) (mneg (S.b e) (Modal.var (ix (S.tgt e)))))) h
  rcases h1 with hax_occ | hlit_occ
  · exact absurd hax_occ (not_occurs_of_letterless (hax (S.clk e)))
  · exact ⟨S.tgt e, (occurs_mneg hlit_occ).symm⟩

theorem modalized_mtoModal (S : MSys V E C) (ax : C → Modal) :
    ∀ q ∈ mvars S, ∀ n ∈ mvars S, Modal.Modalized q (mtoModal S ax n) := by
  intro q _ n hn
  have hn' := List.mem_range.1 hn
  simp only [mtoModal, hn', ↓reduceDIte]
  exact modalized_msent S ax q _

theorem isSolution_msol (S : MSys V E C) (ax : C → Modal) :
    Modal.IsSolution (mvars S) (mtoModal S ax) (msol S ax) :=
  Modal.IsSolution.solve List.nodup_range (modalized_mtoModal S ax)

theorem msol_letterless (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (v : V) :
    (msol S ax (ix v)).Letterless := by
  refine letterless_of_not_occurs fun q hq => ?_
  obtain ⟨hq', m, hm, ho⟩ :=
    (Modal.isSolution_solve (mvars S) (mtoModal S ax) List.nodup_range
      (modalized_mtoModal S ax)).2.1 (ix v) (ix_mem S v) q hq
  have hm' := List.mem_range.1 hm
  simp only [mtoModal, hm', ↓reduceDIte] at ho
  obtain ⟨w, rfl⟩ := occurs_msent S hax ho
  exact hq' (ix_mem S w)

theorem bind_msol_letterless (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless)
    (v : V) : (Modal.bind (msol S ax) (msent S ax v)).Letterless := by
  refine letterless_of_not_occurs fun q hq => ?_
  obtain ⟨m, hm, hq⟩ := Modal.occurs_bind hq
  obtain ⟨w, rfl⟩ := occurs_msent S hax hm
  exact not_occurs_of_letterless (msol_letterless S hax w) hq

/-- **Exact Level Equivalence (`MSys` ↔ Letterless GL Solution).**
For every multi-clock system `S` and letterless clock-axiom formulas `ax : C → Modal`,
the de Jongh–Sambin solution `msol S ax` has the exact trace of `S.val (clockOfModal ∘ ax)`. -/
theorem lvl_msol (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless)
    (k : ℕ) (v : V) :
    Modal.lvl k (msol S ax (ix v)) = S.val (fun c => clockOfModal (ax c)) k v := by
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have hGL := (isSolution_msol S ax).eq (ix v) (ix_mem S v)
    rw [mtoModal_ix] at hGL
    have hl := letterless_iff (msol_letterless S hax v) (bind_msol_letterless S hax v)
    rw [lvl_eq_of_iff ((Modal.GL_iff_lvl hl).1 hGL k), msent, bind_mneg, lvl_mneg,
      bind_conjL, lvl_conjL, S.val_eq]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_outEdges, decide_eq_true_eq]
    refine forall_congr' fun e => imp_congr_right fun _ => ?_
    rw [bind_mneg, lvl_mneg]
    have hb :
        Modal.lvl k (Modal.bind (msol S ax) (Modal.box (Modal.imp (ax (S.clk e))
          (mneg (S.b e) (Modal.var (ix (S.tgt e))))))) =
        decide (S.boxAt (fun c => clockOfModal (ax c)) e k) := by
      show Modal.lvl k (Modal.box (Modal.imp (Modal.bind (msol S ax) (ax (S.clk e)))
        (Modal.bind (msol S ax) (mneg (S.b e) (Modal.var (ix (S.tgt e))))))) = _
      rw [bind_letterless _ (hax (S.clk e)), Modal.lvl_box, bind_mneg]
      apply decide_eq_decide.2
      unfold MSys.boxAt MSys.lit clockOfModal
      refine forall_congr' fun m => imp_congr_right fun hm => ?_
      rw [Modal.lvl_imp, lvl_mneg]
      show (!Modal.lvl m (ax (S.clk e)) || (S.b e ^^ Modal.lvl m (msol S ax (ix (S.tgt e))))) = true ↔
        (Modal.lvl m (ax (S.clk e)) = true →
          (S.val (fun c => clockOfModal (ax c)) m (S.tgt e) ^^ S.b e) = true)
      rw [ih m hm, Bool.xor_comm]
      cases Modal.lvl m (ax (S.clk e)) <;> simp
    rw [hb]

/-- **Exact Limit Equivalence.** The eventual value `Modal.lim` of `msol S ax`
equals `S.limit (clockOfModal ∘ ax)`. -/
theorem lim_msol (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (v : V) :
    Modal.lim (msol S ax (ix v)) = S.limit (fun c => clockOfModal (ax c)) v := by
  obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (fun c => clockOfModal (ax c)) v
  let K := max N (Modal.bd (msol S ax (ix v)))
  have h1 : Modal.lvl K (msol S ax (ix v)) = Modal.lim (msol S ax (ix v)) :=
    Modal.lvl_eq_lim (le_max_right _ _)
  have h2 : Modal.lvl K (msol S ax (ix v)) = S.limit (fun c => clockOfModal (ax c)) v := by
    rw [lvl_msol S hax K v]
    exact hN K (le_max_left _ _)
  rw [← h1, h2]

/-! ### Arithmetical Realization in `env` (`Incomplete`) -/

private theorem realC_congr_occurs {T : PR} {σ₁ σ₂ : ℕ → VExpr} :
    ∀ {A : Modal}, (∀ q, Modal.Occurs q A → σ₁ q = σ₂ q) → A.realC T σ₁ = A.realC T σ₂
  | .var q, h => h q rfl
  | .bot, _ => rfl
  | .imp A B, h => by
    show VExpr.forallE (A.realC T σ₁) (B.realC T σ₁) = .forallE (A.realC T σ₂) (B.realC T σ₂)
    rw [realC_congr_occurs fun q hq => h q (Or.inl hq),
      realC_congr_occurs fun q hq => h q (Or.inr hq)]
  | .box A, h => by
    show ProvC T (A.realC T σ₁) = ProvC T (A.realC T σ₂)
    rw [realC_congr_occurs (A := A) h]

private theorem real_congr_occurs {T : Tables} {σ₁ σ₂ : ℕ → VExpr} {A : Modal}
    (h : ∀ q, Modal.Occurs q A → σ₁ q = σ₂ q) :
    A.real T σ₁ = A.real T σ₂ := by
  rw [Modal.real_eq, Modal.real_eq, realC_congr_occurs h]

private theorem realC_bind {T : PR} (s : ℕ → Modal) (σ : ℕ → VExpr) :
    ∀ A : Modal, (Modal.bind s A).realC T σ = A.realC T (fun q => (s q).realC T σ)
  | .var _ => rfl
  | .bot => rfl
  | .imp A B => by
    show VExpr.forallE ((Modal.bind s A).realC T σ) ((Modal.bind s B).realC T σ) =
      .forallE (A.realC T _) (B.realC T _)
    rw [realC_bind s σ A, realC_bind s σ B]
  | .box A => by
    show ProvC T ((Modal.bind s A).realC T σ) = ProvC T (A.realC T _)
    rw [realC_bind s σ A]

private theorem real_bind_eq {T : Tables} (s : ℕ → Modal) (σ : ℕ → VExpr) (A : Modal) :
    (Modal.bind s A).real T σ = A.real T (fun q => (s q).real T σ) := by
  rw [Modal.real_eq, Modal.real_eq, realC_bind]
  congr 1
  funext q
  exact (Modal.real_eq T σ (s q)).symm

/-- The canonical closed arithmetical realization of vertex `v`'s fixed-point solution. -/
noncomputable def arithSol (S : MSys V E C) (ax : C → Modal) (T : Tables) (v : V) : VExpr :=
  (msol S ax (ix v)).real T (fun _ => falseS)

/-- **Arithmetical Fixed-Point Equations.** The realized arithmetical sentences
`arithSol S ax T v` provably satisfy the exact multi-clock fixed-point
equations of `(S, ax)` inside `env`. -/
theorem arith_satisfies_eqs (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS)
    (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (v : V) :
    Provable env (arithSol S ax T v ↔ₒ
      (msent S ax v).real T (realEnv (arithSol S ax T) (fun _ => falseS))) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have hGL := (isSolution_msol S ax).eq (ix v) (ix_mem S v)
  rw [mtoModal_ix] at hGL
  obtain ⟨g1, g2⟩ := Modal.GL_of_iff hGL
  have hreal_bind :
      (Modal.bind (msol S ax) (msent S ax v)).real T (fun _ => falseS) =
        (msent S ax v).real T (realEnv (arithSol S ax T) (fun _ => falseS)) := by
    rw [real_bind_eq]
    refine real_congr_occurs fun q hq => ?_
    obtain ⟨w, rfl⟩ := occurs_msent S hax hq
    rw [realEnv_ix]
    rfl
  have tyX := Modal.realTy' (env := env) (T := T) (fun _ => Obj.falseT) (msol S ax (ix v))
  have tyY := Modal.realTy' (env := env) (T := T) (fun _ => Obj.falseT)
    (Modal.bind (msol S ax) (msent S ax v))
  have r1 : Thm env [] (Obj.imp (arithSol S ax T v)
      ((Modal.bind (msol S ax) (msent S ax v)).real T (fun _ => falseS))) := by
    unfold arithSol
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyY)]
    exact GL_sound env hwf hext hT hdne (fun _ => Incomplete.falseT) g1
  have r2 : Thm env [] (Obj.imp ((Modal.bind (msol S ax) (msent S ax v)).real T (fun _ => falseS))
      (arithSol S ax T v)) := by
    unfold arithSol
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyX)]
    exact GL_sound env hwf hext hT hdne (fun _ => Incomplete.falseT) g2
  have hiff := (Thm.iffI (env := env) tyX tyY r1 r2).provable
  rwa [hreal_bind] at hiff

/-- **Arithmetical Truth (`Modal.tr env T`) = Limit.** Under `env.WF`,
`natEnv ≤ env`, `TablesFor env T`, `Provable env dneS`, and `HaltsSound env`,
`Modal.tr env T` (interpreting `□` as `Provable env` of its realization) of
`msol S ax (ix v)` equals `S.limit (clockOfModal ∘ ax) v = true`. -/
theorem arith_tr_iff_limit (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (v : V) :
    (msol S ax (ix v)).tr env T ↔ S.limit (fun c => clockOfModal (ax c)) v = true := by
  rw [tr_iff_lim env hwf hext hT hdne hS (msol_letterless S hax v), lim_msol S hax v]

/-- **Base Arithmetical Provability.** `env` proves `arithSol S ax T v` iff `v`
is provable on the full base clock `fullClock`. -/
theorem arith_provable_base_iff (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (v : V) :
    Provable env (arithSol S ax T v) ↔
      S.Provable (fun c => clockOfModal (ax c)) fullClock v := by
  unfold arithSol MSys.Provable
  rw [provable_iff_lvl env hwf hext hT hdne hS (msol_letterless S hax v)]
  simp only [lvl_msol S hax, fullClock, forall_true_left]

/-- **Implicational Extended Provability.** Base-environment provability of the
implication `(Modal.imp (ax c) (msol S ax (ix v))).real T (fun _ => falseS)` in
`env` matches `S.Provable (clockOfModal ∘ ax) (clockOfModal (ax c)) v`. -/
theorem arith_provable_ext_iff (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (c : C) (v : V) :
    Provable env ((Modal.imp (ax c) (msol S ax (ix v))).real T (fun _ => falseS)) ↔
      S.Provable (fun d => clockOfModal (ax d)) (clockOfModal (ax c)) v := by
  have hll : (Modal.imp (ax c) (msol S ax (ix v))).Letterless :=
    ⟨hax c, msol_letterless S hax v⟩
  rw [provable_iff_lvl env hwf hext hT hdne hS hll]
  unfold MSys.Provable clockOfModal
  refine forall_congr' fun n => ?_
  rw [Modal.lvl_imp, lvl_msol S hax]
  show ((!Modal.lvl n (ax c) || S.val (fun d => clockOfModal (ax d)) n v) = true) ↔
    (Modal.lvl n (ax c) = true → S.val (fun d => clockOfModal (ax d)) n v = true)
  cases Modal.lvl n (ax c) <;> simp

/-- **Extended Arithmetical Holes.** Vertex `v` is a hole for clock `c` in the
sentence family compiled for `ax` iff `msol S ax (ix v)` holds under
`Modal.tr env T` and the implication `ax c → msol S ax (ix v)` is not provable
in `env`. -/
theorem arith_isHole_ext_iff (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env)
    (S : MSys V E C) {ax : C → Modal} (hax : ∀ c, (ax c).Letterless) (c : C) (v : V) :
    S.IsHole (fun d => clockOfModal (ax d)) (clockOfModal (ax c)) v ↔
      (msol S ax (ix v)).tr env T ∧
      ¬ Provable env ((Modal.imp (ax c) (msol S ax (ix v))).real T (fun _ => falseS)) := by
  unfold MSys.IsHole
  rw [arith_tr_iff_limit env hwf hext hT hdne hS S hax v,
    arith_provable_ext_iff env hwf hext hT hdne hS S hax c v]

end Compile

end Parallaxis.Arith
