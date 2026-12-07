import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.PathCategory.MorphismProperty
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientGeneratorSquares

section

/-! # Coefficient change on the original polynomial Execution diagram -/

universe u v hv c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

/-- For two already descended functors, the original generator squares
suffice to check all naturality squares in the quotient. -/
def executionComparisonOfGenerators {Q : Type v} [Quiver.{hv} Q]
    {C : Type c} [Category.{hc} C] (r : HomRel (Paths Q))
    (F G : CategoryTheory.Quotient r ⥤ C)
    (components : ∀ v : Q,
      F.obj ((CategoryTheory.Quotient.functor r).obj v) ≅
        G.obj ((CategoryTheory.Quotient.functor r).obj v))
    (generators : ∀ {v w : Q} (e : v ⟶ w),
      F.map ((CategoryTheory.Quotient.functor r).map e.toPath) ≫ (components w).hom =
        (components v).hom ≫ G.map ((CategoryTheory.Quotient.functor r).map e.toPath)) :
    F ≅ G :=
  CategoryTheory.Quotient.natIsoLift r
    (Paths.liftNatIso (F := CategoryTheory.Quotient.functor r ⋙ F)
      (G := CategoryTheory.Quotient.functor r ⋙ G) components (fun {_ _} e => generators e))

end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original coefficient comparison through the specialized Execution lift -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients

/-- Fix the existing finite Execution type and the native total category
while both diagram functors are independent variables. -/
private def polynomialExecutionComparisonOfGenerators {S : Type u} [CommRing S]
    (shape : FiniteDiagramPresentation.{u})
    (F G : shape.Execution ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics S))
    (components : ∀ v : shape.Vertex,
      F.obj ((CategoryTheory.Quotient.functor shape.NamedRelation).obj v) ≅
        G.obj ((CategoryTheory.Quotient.functor shape.NamedRelation).obj v))
    (generators : ∀ {v w : shape.Vertex} (e : v ⟶ w),
      F.map ((CategoryTheory.Quotient.functor shape.NamedRelation).map e.toPath) ≫
        (components w).hom =
          (components v).hom ≫
            G.map ((CategoryTheory.Quotient.functor shape.NamedRelation).map e.toPath)) :
    F ≅ G :=
  executionComparisonOfGenerators (Q := shape.Vertex)
    (C := TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics S))
    shape.NamedRelation F G components (fun {_ _} e => generators e)

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- Changing coefficients in the original semantic record and reading its
Execution diagram agrees with changing coefficients on the original diagram. -/
def originalPolynomialCoefficientExecutionIso (D : SemanticDiagram P R) :
    originalPolynomialExecutionDiagram P ((semanticDiagramCoefficientFunctor b).obj D) ≅
      originalPolynomialExecutionDiagram P D ⋙ totalFunctor b.toRingHom :=
  polynomialExecutionComparisonOfGenerators P.shape
    (originalPolynomialExecutionDiagram P ((semanticDiagramCoefficientFunctor b).obj D))
    (originalPolynomialExecutionDiagram P D ⋙ totalFunctor b.toRingHom)
    (originalPolynomialCoefficientVertex P b D)
    (fun {_ _} e => originalPolynomialCoefficientGenerator_square P b D e)

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Coefficient change on the original polynomial Execution diagram -/

universe u v hv c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalCoefficientDiagrams
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams

/-- On every ordinary Execution arrow the comparison's scalar-change leg
uses exactly the original coefficient action on state followed by χ. -/
theorem originalPolynomialCoefficientExecution_state (D : SemanticDiagram P R)
    {v w : P.shape.Execution} (p : v ⟶ w) :
    let F := originalPolynomialExecutionDiagram P D
    let a := F.map p
    ((totalFunctor b.toRingHom).map a).fiber =
      (polynomialCoefficientFamily.coefficientChange
        (CommRingCat.ofHom b.toRingHom) (F.obj v).base).map a.fiber ≫
        (polynomialCoefficientFamily.interchange
          (CommRingCat.ofHom b.toRingHom) a.base).hom.app (F.obj w).fiber :=
  totalFunctor_state b.toRingHom ((originalPolynomialExecutionDiagram P D).map p)

end OriginalCoefficientDiagrams
end SHIGURE.ConstrainedChanges
end

end
