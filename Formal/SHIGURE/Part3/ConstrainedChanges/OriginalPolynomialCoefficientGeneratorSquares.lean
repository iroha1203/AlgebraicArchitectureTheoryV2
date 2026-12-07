import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientGeneratorReadouts

/-! # The original native coefficient square on actual Execution generators -/

universe u c h
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

/-- Substitute the horizontal arrows in the original native square.
The hypothesis is in the orientation of the native coefficient theorem. -/
private theorem coefficientGeneratorSquare_congr {C : Type c} [CategoryStruct.{h} C]
    {X Y X' Y' : C} (left : X ⟶ X') (right : Y ⟶ Y')
    {oldSource source : X ⟶ Y} {oldTarget target : X' ⟶ Y'}
    (square : left ≫ oldTarget = oldSource ≫ right)
    (sourceEq : oldSource = source) (targetEq : oldTarget = target) :
    source ≫ right = left ≫ target :=
  (congrArg (fun f => f ≫ right) sourceEq).symm.trans
    (square.symm.trans (congrArg (fun f => left ≫ f) targetEq))

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams

/-- The original native edge square reads the two genuine Execution
generator arrows using the same coefficient identifications. -/
theorem originalPolynomialCoefficientGenerator_square (D : SemanticDiagram P R)
    {v w : P.shape.Vertex} (e : v ⟶ w) :
    (originalPolynomialExecutionDiagram P ((semanticDiagramCoefficientFunctor b).obj D)).map
        ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.toPath) ≫
      (originalPolynomialCoefficientVertex P b D w).hom =
        (originalPolynomialCoefficientVertex P b D v).hom ≫
          (originalPolynomialExecutionDiagram P D ⋙ totalFunctor b.toRingHom).map
            ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.toPath) :=
  coefficientGeneratorSquare_congr
    (C := TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics S))
    (originalPolynomialCoefficientVertex P b D v).hom
    (originalPolynomialCoefficientVertex P b D w).hom
    (original_edge P P.shape rfl b D ⟨v, w, e⟩)
    (originalPolynomialCoefficientChangedGenerator_readout P b D e)
    (originalPolynomialCoefficientMappedGenerator_readout P b D e)

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end
