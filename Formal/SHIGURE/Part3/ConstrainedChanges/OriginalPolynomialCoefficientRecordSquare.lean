import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordData

/-! # Coefficient naturality of the original polynomial Execution reader -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- The four original comparison arrows commute at every original vertex. -/
theorem originalPolynomialCoefficientRecordSquare_commutes : (originalPolynomialCoefficientRecordSquare P b).Commutes := by
  intro D E a v
  dsimp only [originalPolynomialCoefficientRecordSquare]
  unfold polynomialCoefficientSourceMap polynomialCoefficientTargetMap polynomialCoefficientVertexMap
  apply total_hom_ext
  · have sourceBase := original_vertex_base P P.shape rfl b D v.as
    have targetBase := original_vertex_base P P.shape rfl b E v.as
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      originalPolynomialVertexComparison_base, sourceBase, targetBase, totalFunctor_base]
    rfl
  intro K inst alg
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext ⟨s, x⟩
  simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply]
  rw [originalPolynomialVertexComparison_points]
  rw [semanticDiagramCoefficientFunctor_map_hom_apply]
  have source := original_vertex_point P P.shape rfl b D K v.as s x
  change PolynomialIndexedPoints.map K (eqToHom (original_vertex P P.shape rfl b D v.as))
      ⟨s, x⟩ = ⟨s, x⟩ at source
  rw [source, totalFunctor_points, originalPolynomialVertexComparison_points]
  exact original_vertex_point P P.shape rfl b E K v.as s ((a.vertexIso v.as).hom.app K s x)


end SHIGURE.ConstrainedChanges
end
