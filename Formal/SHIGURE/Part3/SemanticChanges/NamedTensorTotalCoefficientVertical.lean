import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalNativeCoefficientComponents
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalVerticalMaps

/-! # Total coefficient transport of original vertical arrows -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- On vertical arrows, the actual total coefficient action is the native
scalar extension in the original theory's fiber. -/
theorem mixedTotalCoefficientChange_vertical (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (i : J) {A B : Models (E.obj i) R}
    (h : A ⟶ B) :
    (mixedTotalCoefficientChange E b).map
        ((Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) i).map h) =
      (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E S) i).map
        ((coefficientChange (E.obj i) b).map h) := by
  let α : mixedSemantics E R ⟶ mixedSemantics E S := (mixedCoefficientFamily E).map b.toLoc
  exact NativeFixedReduct.totalMap_vertical α i h

end SHIGURE.SemanticChanges.TensorTheory
