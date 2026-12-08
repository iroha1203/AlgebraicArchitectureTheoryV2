import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeTotalCoefficientCompositionReadback

/-! # Evaluate the original native tensor total coefficient compositor -/

universe u j h v w

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The original tensor total compositor includes the native coefficient
compositor on the original theory fiber. -/
theorem mixedTotalCoefficientComposition_hom {k : Type u} [CommRing k]
    {J : Type j} [Category.{h} J] (E : J ⥤ Presentation k)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (X : TotalCategory (mixedSemantics E R)) :
    (mixedTotalCoefficientComposition E b c).hom.app X =
      (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E T) X.base).map
        (((mixedCoefficientFamily E).coefficientComposition b c X.base).hom.app X.fiber) :=
  TotalModificationTransport.coefficientComposition_hom (mixedCoefficientFamily E) b c X

end SHIGURE.SemanticChanges.TensorTheory
