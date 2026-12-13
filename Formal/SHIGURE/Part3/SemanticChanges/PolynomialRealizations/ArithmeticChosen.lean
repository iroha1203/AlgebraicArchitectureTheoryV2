import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryLaw
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Keeping the actual chosen interpretations and their supports

The original closed contexts already track the translations and all of
their derivation trees. The additional equations in each context have
types in its selected signature, so cannot refer to a discarded operation.
Only the permission of the induced arrows needs checking. In particular,
no new unit or composition witness is supplied with the equations.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory Opposite SemanticChanges DeclarationContext ArithmeticTheory

variable {J : Type j} [Category.{v} J]

/-- Scalar equations for each original closed context and each original theory index. -/
structure ContextEquations (k : Type u) (D : SetTheory.ChosenInterpretations.{u} J) where
  index (C : D.ClosedContextFamily) (i : J) : Type u
  law (C : D.ClosedContextFamily) (i : J) :
    index C i → ArithmeticEquation k (Selected.signature (C.val i))

namespace ContextEquations

variable {k : Type u} {D : SetTheory.ChosenInterpretations.{u} J}
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (L : ContextEquations k D)

/-- At an index the original theory uses exactly the remaining declarations. -/
def atIndex (C : D.ClosedContextFamily) (i : J) : ArithmeticTheory k :=
  ⟨(ContextFamilies.chosenTheory D C).obj i, L.index C i, L.law C i⟩

/-- The arrow to test is the actual restricted representative of Setting 7.1. -/
def arrow (C : D.ClosedContextFamily) {i t : J} (f : i ⟶ t) :
    (L.atIndex C i).theory ⟶ (L.atIndex C t).theory :=
  (ContextFamilies.chosenTheory D C).map f

/-- The arrow for an inclusion is the original typed declaration inclusion. -/
def inclusion {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J) :
    (L.atIndex C i).theory ⟶ (L.atIndex E i).theory :=
  (ContextFamilies.contextTheory (D.presentation i)).map (homOfLE (e i))

/-- The permission test for the given family uses exactly the original supported tree. -/
theorem arrow_eq (C : D.ClosedContextFamily) {i t : J} (f : i ⟶ t) :
    L.arrow C f = ObjectProperty.homMk
      (Theory.ofInterpretation (C.property.representative f).restrictedInterpretation) := rfl

/-- Testing a restriction uses the very same context translation as the native semantics. -/
theorem inclusion_eq {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J) :
    L.inclusion e i = ObjectProperty.homMk
      (Theory.ofInterpretation (SetTheory.contextInterpretation (e i))) := rfl

variable [CommRing k]
  (acts : ∀ (C : D.ClosedContextFamily) {i t : J} (f : i ⟶ t),
    Permitted (S := L.atIndex C i) (T := L.atIndex C t) (L.arrow C f))
  (keeps : ∀ {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J),
    Permitted (S := L.atIndex C i) (T := L.atIndex E i) (L.inclusion e i))

/-- The new theory functor has the same domain, retaining even coincident translations. -/
def chosen (C : D.ClosedContextFamily) : J ⥤ ArithmeticTheory k where
  obj := L.atIndex C
  map f := ⟨L.arrow C f, acts C f⟩
  map_id i := Subtype.ext ((ContextFamilies.chosenTheory D C).map_id i)
  map_comp f g := Subtype.ext ((ContextFamilies.chosenTheory D C).map_comp f g)

/-- The lifted arrows of the context order compose by ordinary declaration inclusion. -/
def restrictions (i : J) : D.ClosedContextFamily ⥤ ArithmeticTheory k where
  obj C := L.atIndex C i
  map e := ⟨L.inclusion (leOfHom e) i, keeps (leOfHom e) i⟩
  map_id C := Subtype.ext ((D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_id C)
  map_comp f g := Subtype.ext ((D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_comp f g)

end ContextEquations
end SHIGURE.PolynomialRealizations
