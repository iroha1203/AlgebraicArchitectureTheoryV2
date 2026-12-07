import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCoefficientNormalization
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # The native total coefficient unit on all original polynomial arrows -/

universe u d hd j hj c hc

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges Pseudofunctor.CoGrothendieck
  NativeDecoratedTransport PolynomialTotalTerminals
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private abbrev poly := polynomialCoefficientFamily

variable (A : CommRingCat.{u})

/-- The ordinary unit of the total polynomial coefficient pseudofunctor. -/
private def wholeUnit :
    totalCoefficientMap poly (𝟙 A) ≅ 𝟭 (TotalCategory (poly.obj ⟨A⟩)) :=
  Cat.Hom.toNatIso ((totalCoefficientFamily poly).mapId ⟨A⟩)

/-- The lifting unit inserts the original fixed-fiber unit and the equality from the total lift. -/
private theorem wholeUnit_hom_generic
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

/-- A fiber equality gives the actual whole unit component by functoriality of inclusion. -/
private theorem wholeUnit_equality_generic
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) (R : D)
    (X : TotalCategory (G.obj ⟨R⟩))
    (fiber : ∃ e, (G.coefficientUnit R X.base).hom.app X.fiber = eqToHom e) :
    ∃ e, (Cat.Hom.toNatIso ((totalCoefficientFamily G).mapId ⟨R⟩)).hom.app X = eqToHom e := by
  obtain ⟨e, fiber⟩ := fiber
  rw [wholeUnit_hom_generic G R X, fiber, eqToHom_map]
  exact ⟨_, rfl⟩

/-- Its components are actual equality transports on the same whole model. -/
private theorem wholeUnit_equality (X : TotalCategory (poly.obj ⟨A⟩)) :
    ∃ e, (wholeUnit A).hom.app X = eqToHom e := by
  apply wholeUnit_equality_generic poly A X
  rw [polynomialCoefficientFamily_coefficientUnit, eqToIso.hom, eqToHom_app]
  exact ⟨_, rfl⟩

/-- The original total coefficient action along the identity is the
identity functor on all native polynomial theory-changing arrows. -/
theorem totalFunctor_id {R : Type u} [CommRing R] :
    totalFunctor (RingHom.id R) = 𝟭 (TotalCategory (polynomialTotalSemantics R)) :=
  Functor.ext_of_iso (wholeUnit (CommRingCat.of R))
    (fun X => (wholeUnit_equality (CommRingCat.of R) X).choose)
    (fun X => (wholeUnit_equality (CommRingCat.of R) X).choose_spec)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
