import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # The actual scheme coefficient unit on whole polynomial diagrams -/

universe u d hd j hj c hc
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private abbrev poly := LocallyFreePolynomialModels.schemeCoefficientFamily

private theorem totalCoefficientUnit_hom
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) (R : D)
    (a : TotalCategory (G.obj ⟨R⟩)) :
    (Cat.Hom.toNatIso ((totalCoefficientFamily G).mapId ⟨R⟩)).hom.app a =
      (ι (G.obj ⟨R⟩) a.base).map ((G.coefficientUnit R a.base).hom.app a.fiber) := by
  let p := map_id_eq (G.obj ⟨R⟩)
  change ((totalHomMap _ _).map (G.mapId ⟨R⟩).hom).app a ≫
      (eqToHom (congrArg Functor.toCatHom p)).toNatTrans.app a = _
  rw [Cat.eqToHom_app, eqToHom_refl]
  let h := (ι (G.obj ⟨R⟩) a.base).map ((G.coefficientUnit R a.base).hom.app a.fiber)
  change h ≫ 𝟙 _ = h
  exact Category.comp_id h

/-- The scheme coefficient unit is the native total modification on all
locally free models and every original theory-changing arrow. -/
def nativePolynomialPullbackUnit (X : Scheme.{u}) :
    nativePolynomialPullback (𝟙 X) ≅ 𝟭 (TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  Cat.Hom.toNatIso ((totalCoefficientFamily poly).mapId ⟨op X⟩)

/-- The forward whole unit reads exactly the original model identity cell
and remains at the original theory. -/
theorem nativePolynomialPullbackUnit_hom (X : Scheme.{u})
    (a : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (nativePolynomialPullbackUnit X).hom.app a =
      (ι (sheafPolynomialDiagramSemantics X) a.base).map
        ((LocallyFreePolynomialModels.pullbackId (T := a.base.obj) X).hom.app a.fiber) := by
  let lift := ι (sheafPolynomialDiagramSemantics X) a.base
  let read (e : LocallyFreePolynomialModels.pullbackFunctor (T := a.base.obj) (𝟙 X) ≅ 𝟭 _) :=
    lift.map (e.hom.app a.fiber)
  have coefficient := LocallyFreePolynomialModels.schemeCoefficientFamily_coefficientUnit (op X) a.base
  exact (totalCoefficientUnit_hom poly (op X) a).trans (congrArg read coefficient)

end SHIGURE.ConstrainedChanges
