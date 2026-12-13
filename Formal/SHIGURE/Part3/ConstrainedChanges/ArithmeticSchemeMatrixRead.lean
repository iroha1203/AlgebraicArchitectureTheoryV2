import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates

/-! # Reading the original triangle on an independent locus

## Implementation notes

The object test only cuts down the objects. Extract the real
comparison before passing to matrices.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits

/-- Construction 8.8. An independent object test adds no condition
on comparisons besides the actual triangle at the specified endpoint. -/
def originalTriangle {X M : Type*} [Groupoid X] [Category* M] (B : ObjectProperty X)
    (F : X ⥤ M) (a : M) (x y : EndpointFiber (B.ι ⋙ F) a) :
    (x ⟶ y) ≃ {f : x.fst.obj ⟶ y.fst.obj // F.map f ≫ y.iso.hom = x.iso.hom} where
  toFun f := ⟨f.fst.hom, endpointFiber_hom_condition _ _ f⟩
  invFun f := endpointFiberHom _ _ (ObjectProperty.homMk f.val) f.property
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
