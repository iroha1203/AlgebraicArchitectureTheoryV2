import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientVerticalPoints
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordIsoTools

/-! # Coefficient naturality of the original polynomial Execution reader -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- The original generator construction has the original coefficient
identification at every object of the Execution quotient. -/
theorem originalPolynomialCoefficientExecutionIso_component (D : SemanticDiagram P R)
    (v : P.shape.Execution) :
    (originalPolynomialCoefficientExecutionIso P b D).hom.app v =
      eqToHom (original_vertex P P.shape rfl b D v.as) :=
  match v with
  | ⟨_⟩ => rfl

/-- Read the original vertex after its record coefficients have changed. -/
abbrev polynomialCoefficientSourceModel (D : SemanticDiagram P R) (v : P.shape.Execution) :=
  (polynomialExecutionVertexTotal P v.as).obj ((semanticDiagramCoefficientFunctor b).obj D)

/-- Vertex construction for Theorem 8.6, step 5. Applying total coefficient transport after
evaluation supplies the target for comparison with the transported execution. -/
abbrev polynomialCoefficientTargetModel (D : SemanticDiagram P R) (v : P.shape.Execution) :=
  (totalFunctor b.toRingHom).obj ((polynomialExecutionVertexTotal P v.as).obj D)

/-- Read the original comparison after applying the record coefficient functor. -/
def polynomialCoefficientSourceMap {D E : SemanticDiagram P R} (a : D ⟶ E) (v : P.shape.Execution) :
    polynomialCoefficientSourceModel P b D v ⟶ polynomialCoefficientSourceModel P b E v :=
  (polynomialExecutionVertexTotal P v.as).map ((semanticDiagramCoefficientFunctor b).map a)

/-- Apply the native coefficient functor to the original vertex comparison. -/
def polynomialCoefficientTargetMap {D E : SemanticDiagram P R} (a : D ⟶ E) (v : P.shape.Execution) :
    polynomialCoefficientTargetModel P b D v ⟶ polynomialCoefficientTargetModel P b E v :=
  (totalFunctor b.toRingHom).map ((polynomialExecutionVertexTotal P v.as).map a)

/-- Read the original coefficient identification in its two corresponding vertices. -/
def polynomialCoefficientVertexMap (D : SemanticDiagram P R) (v : P.shape.Execution) :
    polynomialCoefficientSourceModel P b D v ⟶ polynomialCoefficientTargetModel P b D v :=
  eqToHom (original_vertex P P.shape rfl b D v.as)

/-- The original changed record reader has the same comparison component. -/
theorem polynomialCoefficientSourceMap_readout {D E : SemanticDiagram P R} (a : D ⟶ E)
    (v : P.shape.Execution) :
    HEq (((originalPolynomialExecutionRecords (R := S) P).map
        ((semanticDiagramCoefficientFunctor b).map a)).iso.hom.app v)
      (polynomialCoefficientSourceMap P b a v) :=
  heq_of_eq (originalPolynomialExecutionComparison_component P
    ((semanticDiagramCoefficientFunctor b).map a) v)

/-- The native transport reads the same original comparison component. -/
theorem polynomialCoefficientTargetMap_readout {D E : SemanticDiagram P R} (a : D ⟶ E)
    (v : P.shape.Execution) :
    HEq ((totalFunctor b.toRingHom).map
        (((originalPolynomialExecutionRecords (R := R) P).map a).iso.hom.app v))
      (polynomialCoefficientTargetMap P b a v) :=
  heq_of_eq (congrArg (fun f => (totalFunctor b.toRingHom).map f)
    (originalPolynomialExecutionComparison_component P a v))

/-- The actual descended coefficient comparison has the original component. -/
theorem polynomialCoefficientVertexMap_readout (D : SemanticDiagram P R) (v : P.shape.Execution) :
    HEq ((originalPolynomialCoefficientExecutionIso P b D).hom.app v) (polynomialCoefficientVertexMap P b D v) :=
  heq_of_eq (originalPolynomialCoefficientExecutionIso_component P b D v)

/-- Keep all four original sides in one comparison of record readers. -/
def originalPolynomialCoefficientRecordSquare :
    CoreDiagramCoefficientSquare (SemanticDiagram P R) P.shape.Execution
      (TotalCategory (polynomialTotalSemantics S)) where
  sourceObj := polynomialCoefficientSourceModel P b
  targetObj := polynomialCoefficientTargetModel P b
  top D E a v := polynomialCoefficientSourceMap P b (D := D) (E := E) a v
  bottom D E a v := polynomialCoefficientTargetMap P b (D := D) (E := E) a v
  side := polynomialCoefficientVertexMap P b


end SHIGURE.ConstrainedChanges
end
