import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # Coefficient units and towers on original indexed semantic objects -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)

omit [Groupoid I] in
/-- Changing along the identity keeps the same original independent
whole diagram, because its original coordinate point is unchanged. -/
theorem object_id (D : IndexedSemanticDiagram P (R := R)) :
    object P (AlgHom.id k R) D = D := by
  rcases D with ⟨i, D⟩
  let e := (P i).ringPointSemanticEquiv (R := R)
  obtain ⟨f, rfl⟩ := e.surjective D
  change (⟨i, fiberObject P (AlgHom.id k R) ⟨i, e f⟩⟩ : IndexedSemanticDiagram P (R := R)) = ⟨i, e f⟩
  rw [fiberObject_eq, ringPointSemanticEquiv_natural]
  rfl

omit [Groupoid I] in
/-- Successive coefficient extension is direct extension of the same
original whole diagram. Both sides preserve its actual original index. -/
theorem object_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    (D : IndexedSemanticDiagram P (R := R)) :
    object P c (object P b D) = object P (c.comp b) D := by
  rcases D with ⟨i, D⟩
  let e := (P i).ringPointSemanticEquiv (R := R)
  obtain ⟨f, rfl⟩ := e.surjective D
  change (⟨i, fiberObject P c ⟨i, fiberObject P b ⟨i, e f⟩⟩⟩ :
      IndexedSemanticDiagram P (R := U)) = ⟨i, fiberObject P (c.comp b) ⟨i, e f⟩⟩
  simp only [e, fiberObject_eq, ringPointSemanticEquiv_natural]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
