import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients

/-! # Coefficient change of an external polynomial endpoint identification

An arbitrary whole native identification changes coefficients at the actual
original indexed coefficient objects. The original quotient base and all
labelled vectors are read independently of simultaneous diagram comparisons.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (b : R →ₐ[k] S)
  {D E : IndexedSemanticDiagram P (R := R)} (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅
    totalAtShape (P E.1) Q (same E.1) E.2 v)

/-- Transport the actual original external identification to the two
coefficient-extended independent diagram vertices. -/
def externalEndpointCoefficientIso :
    totalAtShape (P D.1) Q (same D.1) (object P b D).2 v ≅
      totalAtShape (P E.1) Q (same E.1) (object P b E).2 v :=
  Iso.isoCongr (eqToIso (vertexEquality P Q same b D v)).symm
    (eqToIso (vertexEquality P Q same b E v)).symm ((totalFunctor b.toRingHom).mapIso α)

/-- The coefficient-extended external identification keeps exactly the
original quotient theory arrow. -/
theorem externalEndpointCoefficientIso_base :
    (externalEndpointCoefficientIso P Q same b v α).hom.base = α.hom.base := by
  change (eqToHom (vertexEquality P Q same b D v) ≫
    (totalFunctor b.toRingHom).map α.hom ≫
    eqToHom (vertexEquality P Q same b E v).symm).base = α.hom.base
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    vertexEquality_base P Q same b D v, vertexEquality_inv_base P Q same b E v,
    totalFunctor_base, Category.id_comp, Category.comp_id]

/-- The actual original labelled state function in the prescribed-rank
charts, with both independent endpoint models fixed. -/
def externalEndpointPointReadout (K : Type u) [CommRing K] [Algebra R K] :
    (Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) →
      (Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) :=
  (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm ∘
    PolynomialIndexedPoints.map K α.hom ∘ originalPointEquiv (P D.1) Q (same D.1) K D.2 v

/-- Each prescribed-rank coordinate of the external identification is the
same original state function on the scalar-restricted test algebra. -/
theorem externalEndpointCoefficientIso_chart
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    externalEndpointPointReadout P Q same (D := object P b D) (E := object P b E) v
        (externalEndpointCoefficientIso P Q same b v α) K =
      externalEndpointPointReadout P Q same v α K := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext p
  let targetCoef := originalPointEquiv (P E.1) Q (same E.1) K (object P b E).2 v
  apply targetCoef.injective
  change targetCoef (targetCoef.symm (PolynomialIndexedPoints.map K
    (externalEndpointCoefficientIso P Q same b v α).hom
      (originalPointEquiv (P D.1) Q (same D.1) K (object P b D).2 v p))) =
    targetCoef ((originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm
      (PolynomialIndexedPoints.map K α.hom
        (originalPointEquiv (P D.1) Q (same D.1) K D.2 v p)))
  rw [Equiv.apply_symm_apply]
  apply PolynomialIndexedPoints.eqToHom_injective K (vertexEquality P Q same b E v)
  have state := PolynomialIndexedPoints.isoCongr_points K
    (eqToIso (vertexEquality P Q same b D v)) (eqToIso (vertexEquality P Q same b E v))
    ((totalFunctor b.toRingHom).mapIso α)
    (originalPointEquiv (P D.1) Q (same D.1) K (object P b D).2 v p)
  have source := vertexEquality_pointEquiv P Q same b D v K p
  have target := vertexEquality_pointEquiv P Q same b E v K
    ((originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm
      (PolynomialIndexedPoints.map (R := R) K α.hom
        (originalPointEquiv (P D.1) Q (same D.1) K D.2 v p)))
  rw [Equiv.apply_symm_apply] at target
  exact state.trans ((congrArg
    (PolynomialIndexedPoints.map (R := S) K ((totalFunctor b.toRingHom).map α.hom)) source).trans
      ((congrFun (totalFunctor_points b.toRingHom K α.hom) _).trans target.symm))

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
