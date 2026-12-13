import Formal.SHIGURE.Part1.TranslationComparison

/-! # Derivations identifying a strict binding with its original value graph -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryNonliteralExamples

open CategoryTheory

/-- API for the example: strict binding followed by its bound variable has the
original value graph, using only existing rules and no definedness premise. -/
def letVarGraphAt {T : Theory.{u}} {Γ Δ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s)
    (ρ : Renaming Γ Δ) (y : Var Δ s) :
    Derivation T ((Term.letBind t (.var .here)).graphAt ρ y) (t.graphAt ρ y) ×
    Derivation T (t.graphAt ρ y) ((Term.letBind t (.var .here)).graphAt ρ y) := by
  let p := t.graphAt ρ y
  let body : Formula T.signature (s :: Δ) :=
    (t.graphAt (fun i => .there (ρ i)) .here).conj
      (.atom (.eq .here (.there y)))
  let template : Formula T.signature (s :: s :: Δ) :=
    t.graphAt (fun i => .there (.there (ρ i))) .here
  have atHead : template.rename (Renaming.openHead .here) =
      t.graphAt (fun i => .there (ρ i)) .here := by
    dsimp only [template]
    rw [Term.graphAt_rename]
    rfl
  have atOut : template.rename (Renaming.openHead (.there y)) =
      p.rename (fun i => .there i) := by
    dsimp only [template, p]
    rw [Term.graphAt_rename, Term.graphAt_rename]
    rfl
  have eliminate : Derivation T body (p.rename (fun i => .there i)) := by
    have d := Derivation.eqSubst (T := T) template
      (Var.here : Var (s :: Δ) s) (.there y)
    rw [atHead, atOut] at d
    exact .cut (.andIntro (.andRight _ _) (.andLeft _ _)) d
  have filled : body.rename (Renaming.openHead y) =
      p.conj (.atom (.eq y y)) := by
    simp only [body, Formula.rename_conj, Term.graphAt_rename,
      Formula.rename_atom, Atomic.rename_eq]
    rfl
  have introduce : Derivation T p body.ex := by
    have d := Derivation.existsIntro (T := T) body y
    rw [filled] at d
    exact .cut (.andIntro (.refl _) (.cut (.truth _) (.eqRefl y))) d
  change Derivation T body.ex p × Derivation T p body.ex
  exact ⟨Derivation.existsElimPlain eliminate, introduce⟩

/-- The canonical operation graphs inherit both actual strict-let proof trees. -/
def letVarGraph {T : Theory.{u}} {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s) :
    Derivation T (Term.letBind t (.var .here)).graph t.graph ×
    Derivation T t.graph (Term.letBind t (.var .here)).graph :=
  letVarGraphAt t (fun i => .there i) .here

end SHIGURE.SemanticChanges.ClosedFixedTheoryNonliteralExamples
