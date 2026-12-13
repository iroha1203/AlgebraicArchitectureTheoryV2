import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCoefficientNormalization
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # The native total coefficient tower on every original polynomial arrow -/

universe u d hd j hj c hc

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges Pseudofunctor.CoGrothendieck
  FinitePolynomialEndpointAbsolute NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Use the polynomial coefficient family of Theorem 8.6 to compare consecutive algebra maps on the
total category. -/
private abbrev poly := polynomialCoefficientFamily

variable {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)

/-- This is the owning coefficient compositor on every original total model
and all of its native theory-changing state maps. -/
private def wholeComposition :
    totalCoefficientMap poly f ⋙ totalCoefficientMap poly g ≅
      totalCoefficientMap poly (f ≫ g) :=
  (Cat.Hom.toNatIso ((totalCoefficientFamily poly).mapComp f.toLoc g.toLoc)).symm

/-- Normalizing with the literal composite leaves the original total coefficient component. -/
private theorem normalizedLiteralComposition
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) {R S U : D}
    (f : R ⟶ S) (g : S ⟶ U) (X : TotalCategory (G.obj ⟨R⟩)) :
    normalizedTotalCoefficientIso G f g (f ≫ g) rfl X =
      (Cat.Hom.toNatIso ((totalCoefficientFamily G).mapComp f.toLoc g.toLoc)).symm.app X := by
  simp only [normalizedTotalCoefficientIso, eqToIso_refl, Iso.trans_refl]

/-- The total comparison includes the equality transport on the original fiber. -/
private theorem wholeComponent_eqOf_fiber_eq
    {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
    (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) {R S U : D}
    (f : R ⟶ S) (g : S ⟶ U) (X : TotalCategory (G.obj ⟨R⟩))
    (fiberEquality : ∃ e, (G.coefficientComposition f g X.base).hom.app X.fiber = eqToHom e) :
    ∃ e, ((Cat.Hom.toNatIso ((totalCoefficientFamily G).mapComp f.toLoc g.toLoc)).symm.app X).hom =
      eqToHom e := by
  obtain ⟨e, cell⟩ := fiberEquality
  have native := normalizedTotalCoefficientIso_hom_inclusion G f g (f ≫ g) rfl X
  rw [normalizedLiteralComposition G f g X, cell, eqToHom_trans, eqToHom_map] at native
  exact ⟨_, native⟩

/-- The original polynomial coefficient functors are strict on contracted
objects, so the total comparison is the inclusion of that equality. -/
private theorem wholeComposition_equality (X : TotalCategory (poly.obj ⟨A⟩)) :
    ∃ e, (wholeComposition f g).hom.app X = eqToHom e := by
  change ∃ e,
    ((Cat.Hom.toNatIso ((totalCoefficientFamily poly).mapComp f.toLoc g.toLoc)).symm.app X).hom = eqToHom e
  refine wholeComponent_eqOf_fiber_eq poly f g X ?_
  rw [polynomialCoefficientFamily_coefficientComposition, eqToIso.hom, eqToHom_app]
  exact ⟨_, rfl⟩

/-- Successive coefficient functors agree as actual functors on the total
polynomial semantics. This uses the owning natural compositor, whose
components are all ordinary equality transports of the fixed-rank models. -/
theorem wholeCoefficientFunctors_comp :
    totalCoefficientMap poly f ⋙ totalCoefficientMap poly g =
      totalCoefficientMap poly (f ≫ g) :=
  Functor.ext_of_iso (wholeComposition f g) (fun X => (wholeComposition_equality f g X).choose)
    (fun X => (wholeComposition_equality f g X).choose_spec)

/-- The same law holds for the indexed comparison's native total functor. -/
theorem totalFunctor_comp {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
    (b : R →+* S) (c : S →+* U) :
    totalFunctor b ⋙ totalFunctor c = totalFunctor (c.comp b) :=
  wholeCoefficientFunctors_comp (CommRingCat.ofHom b) (CommRingCat.ofHom c)

/-- The same coefficient tower with any written direct coefficient map
also has equality components after using the specified map equality. -/
theorem normalizedPolynomialCoefficientIsEquality
    (h : A ⟶ C) (same : f ≫ g = h) (X : TotalCategory (poly.obj ⟨A⟩)) :
    ∃ e, normalizedTotalCoefficientIso poly f g h same X = eqToIso e := by
  subst h
  obtain ⟨e, he⟩ := wholeComposition_equality f g X
  rw [normalizedLiteralComposition poly f g X]
  refine ⟨e, Iso.ext ?_⟩
  exact he

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
