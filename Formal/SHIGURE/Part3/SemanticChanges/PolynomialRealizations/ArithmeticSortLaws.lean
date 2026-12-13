import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen

/-! # Two names for the same polynomial Law

Both names express x+x=n•x. The fixed translation of either uses the
second name. Retaining the first name alone therefore fails closure,
even when the remaining equation has exactly the desired syntax.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open CategoryTheory SemanticChanges DeclarationContext ArithmeticTheory

variable {J : Type j} [Category.{v} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {k : Type u} (n : k)

/-- Each selected sort permits two distinct declarations for the same equation. -/
def onSorts : ContextEquations k D where
  Name i := (D.presentation i).signature.SortType × Bool
  support _ a := {.sort a.1}
  law _ a U h :=
    let s : (Selected.signature U).SortType := ⟨a.1, h (Set.mem_singleton _)⟩
    ⟨[s], s, .add (.var .here) (.var .here), .smul n (.var .here)⟩
  tree f a := .symm (.symm (.leaf ((D.rep f).onSort a.1, true)))

/-- Keep every supported name. The original representative retains the image sort. -/
def allSorts (C : D.ClosedContextFamily) : (onSorts D n).Context :=
  ⟨⟨C, fun i => {a | Declaration.sort a.1 ∈ (C.val i).declarations}⟩, by
    constructor
    · exact fun _ _ ha => Set.singleton_subset_iff.mpr ha
    · intro i t f a ha
      exact Set.singleton_subset_iff.mpr ((C.property.representative f).sorts a.1 ha)⟩

/-- No original declaration has to change when all extra Laws are forgotten. -/
theorem empty_le_allSorts (C : D.ClosedContextFamily) :
    (onSorts D n).empty C ≤ allSorts D n C :=
  (onSorts D n).empty_le (allSorts D n C)

/-- Even the identity representative needs the chosen second copy of the equation. -/
theorem first_only_not_closed (C : D.ClosedContextFamily) (i : J)
    (s : (Selected.signature (C.val i)).SortType) :
    ¬ (onSorts D n).Closed C
      (fun t => {a | Declaration.sort a.1 ∈ (C.val t).declarations ∧ a.2 = false}) := by
  intro h
  have e := h.2 (𝟙 i) (s.val, false) ⟨s.property, rfl⟩
    (Set.mem_singleton ((D.rep (𝟙 i)).onSort s.val, true))
  exact Bool.noConfusion e.2

variable [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Both copies type check using the prescribed leaf on the image sort. -/
theorem onSorts_supported : (onSorts D n).Supported where
  weaken _ _ _ := rfl
  check C {_ _} f a := by
    apply LawTree.Checks.symm
    apply LawTree.Checks.symm
    exact .leaf ⟨C.property.2 f a.val a.property (Set.mem_singleton _), rfl⟩

end SHIGURE.PolynomialRealizations.ContextEquations
