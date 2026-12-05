import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeRepresentatives

/-! # Equality of primitive change classes and actual total arrows

Theorem 7.6 at arbitrary independent endpoint theories and models. Equality
of total arrows recovers actual mutual derivability from the quotient theory
component, and then recovers the original primitive maps after their carrier
transport from the whole dependent state component.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

namespace PrimitiveModelMap

variable {S T : Theory.{u}} {i : Interpretation S T} {A : Model S} {B : Model T}

/-- With the interpretation fixed, the whole total arrow determines every
original primitive carrier function. -/
theorem toTotalHom_injective :
    Function.Injective (toTotalHom (i := i) (A := A) (B := B)) := by
  intro H K whole
  have fiber := Pseudofunctor.CoGrothendieck.Hom.congr whole
  have state : H.toModelHom = K.toModelHom := by
    simpa only [eqToHom_refl, Category.comp_id] using fiber
  apply ext
  intro s x
  exact congrArg (fun h : A ⟶ i.pullback.obj B => h.hom.onSort s x) state

end PrimitiveModelMap

namespace PrimitiveChangeRepresentative

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- The primitive relation is exactly equality of actual total arrows.
The reverse implication first recovers mutual derivability from the base
quotient equality, then recovers the transported original carrier maps. -/
theorem related_iff_toTotalHom_eq (X Y : PrimitiveChangeRepresentative A B) :
    Related X Y ↔ X.toTotalHom = Y.toTotalHom := by
  constructor
  · exact toTotalHom_eq_of_related
  · intro whole
    have base : Theory.ofInterpretation X.1 = Theory.ofInterpretation Y.1 :=
      congrArg TotalModel.theory whole
    have same : X.1.Equivalent Y.1 :=
      (Theory.ofInterpretation_eq_iff X.1 Y.1).1 base
    refine ⟨same, PrimitiveModelMap.toTotalHom_injective ?_⟩
    exact (PrimitiveModelMap.transportInterpretation_toTotalHom same X.2).trans whole

end PrimitiveChangeRepresentative

namespace PrimitiveChangeQuotient

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- Two independently supplied representatives have the same class exactly
when mutual derivability transports their entire original raw maps. -/
theorem mk_eq_mk_iff (i j : Interpretation S T)
    (H : PrimitiveModelMap i A B) (K : PrimitiveModelMap j A B) :
    mk i H = mk j K ↔ PrimitiveChangeRepresentative.Related ⟨i, H⟩ ⟨j, K⟩ :=
  Quotient.eq

/-- Equality of representative classes is detected by their actual total arrows. -/
theorem mk_eq_mk_iff_toTotalHom_eq (i j : Interpretation S T)
    (H : PrimitiveModelMap i A B) (K : PrimitiveModelMap j A B) :
    mk i H = mk j K ↔ H.toTotalHom = K.toTotalHom :=
  (mk_eq_mk_iff i j H K).trans
    (PrimitiveChangeRepresentative.related_iff_toTotalHom_eq ⟨i, H⟩ ⟨j, K⟩)

/-- The total-arrow readout loses no primitive change class. -/
theorem toTotalHom_injective :
    Function.Injective (toTotalHom (A := A) (B := B)) := by
  intro X Y
  refine Quotient.inductionOn₂ X Y ?_
  intro X Y whole
  apply Quotient.sound
  exact (PrimitiveChangeRepresentative.related_iff_toTotalHom_eq X Y).2 whole

/-- Any two primitive change classes agree exactly when their whole actual
total arrows agree, including the dependent state component. -/
theorem eq_iff_toTotalHom_eq (X Y : PrimitiveChangeQuotient A B) :
    X = Y ↔ X.toTotalHom = Y.toTotalHom :=
  ⟨congrArg toTotalHom, fun h => toTotalHom_injective h⟩

end PrimitiveChangeQuotient
end SHIGURE.SemanticChanges
