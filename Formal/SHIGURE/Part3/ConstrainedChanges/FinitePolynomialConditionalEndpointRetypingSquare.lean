import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointRetyping

/-! # Retyping both sides of an external endpoint square -/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {M : Type*} [Category M]

/-- Retyping and then restoring an endpoint isomorphism keeps the same
whole isomorphism. -/
theorem endpointIsoRetyping_roundTrip {X X' Y Y' : M}
    (x : X ≅ X') (y : Y ≅ Y') (α : X' ≅ Y') :
    x.symm ≪≫ (x ≪≫ α ≪≫ y.symm) ≪≫ y = α := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A square between the retyped identifications is the same original
square when both comparison arrows are read in their original endpoints. -/
theorem unretypeEndpointSquare {X X' Y Y' W W' Z Z' : M}
    (x : X ≅ X') (y : Y ≅ Y') (w : W ≅ W') (z : Z ≅ Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : W ⟶ Z} {g' : W' ⟶ Z'}
    {αX : X ⟶ W} {αY : Y ⟶ Z}
    (source : f ≫ y.hom = x.hom ≫ f') (target : g ≫ z.hom = w.hom ≫ g')
    (square : f' ≫ (y.inv ≫ αY ≫ z.hom) = (x.inv ≫ αX ≫ w.hom) ≫ g') :
    f ≫ αY = αX ≫ g := by
  apply (cancel_epi x.inv).1
  apply (cancel_mono z.hom).1
  calc
    _ = (x.inv ≫ f) ≫ αY ≫ z.hom := by simp only [Category.assoc]
    _ = (f' ≫ y.inv) ≫ αY ≫ z.hom :=
      congrArg (fun f => f ≫ αY ≫ z.hom) (endpointPresentation_inverse x y source).symm
    _ = f' ≫ (y.inv ≫ αY ≫ z.hom) := Category.assoc _ _ _
    _ = (x.inv ≫ αX ≫ w.hom) ≫ g' := square
    _ = x.inv ≫ αX ≫ (w.hom ≫ g') := by simp only [Category.assoc]
    _ = x.inv ≫ αX ≫ (g ≫ z.hom) :=
      congrArg (fun h => x.inv ≫ αX ≫ h) target.symm
    _ = _ := by simp only [Category.assoc]

end SHIGURE.ConstrainedChanges
