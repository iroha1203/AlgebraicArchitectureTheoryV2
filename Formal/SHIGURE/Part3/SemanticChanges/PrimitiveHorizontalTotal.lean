import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges

/-! # Primitive changes in the actual total category

Theorem 7.7, for the Part I set realization: the quotient theory arrow and
the state arrow reconstructed from the primitive equations form an actual
`TotalModel` arrow. Horizontal composition agrees with its category
composition, including the pullback comparison on carriers.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T U : Theory.{u}} {i : Interpretation S T} {j : Interpretation T U}
  {A : Model S} {B : Model T} {C : Model U}

/-- Theorem 7.6 readout into Construction 2.5, retaining both independent models.
The interpretation supplies the base arrow and the primitive equations supply
its entire state arrow; no total arrow is an input. -/
def PrimitiveModelMap.toTotalHom (H : PrimitiveModelMap i A B) :
    TotalModel.ofModel S A ⟶ TotalModel.ofModel T B :=
  TotalModel.homMk (Theory.ofInterpretation i) H.toModelHom

/-- Theorem 7.7 base projection. Packaging a primitive family as a total arrow keeps the
representative's interpretation class for composing translations. -/
@[simp] theorem PrimitiveModelMap.toTotalHom_theory (H : PrimitiveModelMap i A B) :
    TotalModel.theory H.toTotalHom = Theory.ofInterpretation i := rfl

/-- Theorem 7.7 state projection. The primitive preservation proof supplies the model morphism used
to compute a total composite in the source fiber. -/
@[simp] theorem PrimitiveModelMap.toTotalHom_state (H : PrimitiveModelMap i A B) :
    TotalModel.state H.toTotalHom = H.toModelHom := rfl

/-- API normal form: total readout keeps every original carrier value. -/
@[simp] theorem PrimitiveModelMap.toTotalHom_apply (H : PrimitiveModelMap i A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state H.toTotalHom).hom.onSort s x = H.onSort s x := rfl

/-- The actual total composite has the interpretation-composite base. -/
theorem primitiveHorizontal_total_theory (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) :
    TotalModel.theory (H.toTotalHom ≫ K.toTotalHom) =
      TotalModel.theory (primitiveHorizontal H K).toTotalHom := rfl

/-- Theorem 7.7 on carriers: evaluating the actual total composite removes its
pullback comparison and gives the translated middle component, on every input. -/
theorem primitiveHorizontal_total_comp_apply (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state (H.toTotalHom ≫ K.toTotalHom)).hom.onSort s x =
      K.onSort (i.onSort s) (H.onSort s x) := by
  rw [TotalModel.state_comp]
  change (primitiveHorizontalModelHom H K).hom.onSort s x = _
  exact primitiveHorizontalModelHom_apply H K s x

/-- The recovered horizontal state arrow equals the actual total composite state. -/
theorem primitiveHorizontal_total_state (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) :
    TotalModel.state (H.toTotalHom ≫ K.toTotalHom) =
      TotalModel.state (primitiveHorizontal H K).toTotalHom := by
  apply Model.hom_ext
  intro s x
  exact primitiveHorizontal_total_comp_apply H K s x

/-- Theorem 7.7 readout is equality of actual total arrows, retaining base and state. -/
theorem primitiveHorizontal_toTotalHom (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) :
    (primitiveHorizontal H K).toTotalHom = H.toTotalHom ≫ K.toTotalHom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (primitiveHorizontal H K).toTotalHom (H.toTotalHom ≫ K.toTotalHom) rfl
  simpa only [eqToHom_refl, Category.comp_id] using
    (primitiveHorizontal_total_state H K).symm

end SHIGURE.SemanticChanges
