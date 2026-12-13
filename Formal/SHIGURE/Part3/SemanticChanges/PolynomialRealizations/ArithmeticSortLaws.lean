import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen

/-! # An arithmetic Law on every selected sort

At coefficient one the equation x+x=x forces all carriers to vanish.
At two every module satisfies the equation. Both families have the same
support and the very same translation and restriction proofs.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open CategoryTheory SemanticChanges DeclarationContext ArithmeticTheory

variable {J : Type j} [Category.{v} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {k : Type u} (n : k)

/-- Each sort carries its own equation, using no operation outside the selected context. -/
def onSorts : ContextEquations k D where
  index C i := (Selected.signature (C.val i)).SortType
  law _ _ s := ⟨[s], s, .add (.var .here) (.var .here), .smul n (.var .here)⟩

variable [CommRing k] [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The chosen interpretation carries each Law to the equation on the actual image sort. -/
theorem onSorts_acts (C : D.ClosedContextFamily) {i t : J} (f : i ⟶ t) :
    Permitted (S := (onSorts D n).atIndex C i) (T := (onSorts D n).atIndex C t)
      ((onSorts D n).arrow C f) := by
  rw [arrow_eq]
  apply permitted_of_listed
  exact fun s => ⟨(C.property.representative f).restrictedInterpretation.onSort s, rfl⟩

/-- The inclusion carries the original equation and introduces no extra Law on a retained sort. -/
theorem onSorts_keeps {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J) :
    Permitted (S := (onSorts D n).atIndex C i) (T := (onSorts D n).atIndex E i)
      ((onSorts D n).inclusion e i) := by
  rw [inclusion_eq]
  apply permitted_of_listed
  exact fun s => ⟨(Selected.namesOfLE (e i)).onSort s, rfl⟩

end SHIGURE.PolynomialRealizations.ContextEquations
