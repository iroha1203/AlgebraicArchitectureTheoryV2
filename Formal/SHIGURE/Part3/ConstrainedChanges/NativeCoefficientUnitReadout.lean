import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Read the coefficient unit on the original total category -/

universe d hd j hj c hc

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory SemanticChanges Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The lifting unit inserts the original fixed-fiber unit and the equality from the total lift. -/
theorem totalCoefficientUnit_hom
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) (R : D)
    (X : TotalCategory (G.obj ⟨R⟩)) :
    (Cat.Hom.toNatIso ((totalCoefficientFamily G).mapId ⟨R⟩)).hom.app X =
      (ι (G.obj ⟨R⟩) X.base).map ((G.coefficientUnit R X.base).hom.app X.fiber) := by
  let p := map_id_eq (G.obj ⟨R⟩)
  change ((totalHomMap _ _).map (G.mapId ⟨R⟩).hom).app X ≫
      (eqToHom (congrArg Functor.toCatHom p)).toNatTrans.app X = _
  rw [Cat.eqToHom_app, eqToHom_refl]
  let h := (ι (G.obj ⟨R⟩) X.base).map ((G.coefficientUnit R X.base).hom.app X.fiber)
  change h ≫ 𝟙 _ = h
  exact Category.comp_id h

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
