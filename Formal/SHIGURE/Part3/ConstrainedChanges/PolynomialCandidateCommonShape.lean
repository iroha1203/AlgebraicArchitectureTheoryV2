import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramData
import Mathlib.CategoryTheory.PathCategory.MorphismProperty

/-! # The original common finite shape: generator, word and Execution readback

Every equality is eliminated before any model or pseudofunctor is instantiated.
The two original theories, models, maps and polynomial conditions are untouched.
-/

universe u v w
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateCommonShape
open CategoryTheory
open SHIGURE.SemanticChanges.CompletionCandidates

/-- An original equality of finite shapes gives exactly their original vertex/generator identification. -/
def quiverOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) : P.Vertex ⥤q Q.Vertex := by
  cases h
  exact 𝟭q _

/-- The original common shape gives its full word action, before quotienting any relations. -/
def pathsOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) : Paths P.Vertex ⥤ Paths Q.Vertex := by
  cases h
  exact 𝟭 _

/-- Both directions of the original shape identification act on its full Execution category. -/
def executionOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) : P.Execution ≌ Q.Execution := by
  cases h
  exact CategoryTheory.Equivalence.refl

/-- Original generator identification and its inverse recover the whole first quiver. -/
theorem quiverOfEq_forward_inverse {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) :
    quiverOfEq h ⋙q quiverOfEq h.symm = 𝟭q P.Vertex := by
  cases h
  rfl

/-- The inverse identification likewise recovers the whole second quiver. -/
theorem quiverOfEq_inverse_forward {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) :
    quiverOfEq h.symm ⋙q quiverOfEq h = 𝟭q Q.Vertex := by
  cases h
  rfl

/-- Reading every original word agrees with the original generator identification, including dependent endpoints. -/
theorem pathsOfEq_mapPath {P Q : FiniteDiagramPresentation.{u}} (h : P = Q)
    {x y : P.Vertex} (p : Quiver.Path x y) :
    HEq ((pathsOfEq h).map p) ((quiverOfEq h).mapPath p) := by
  cases h
  exact heq_of_eq (Prefunctor.mapPath_id p).symm

/-- The original full Execution functor reads every original word as its same identified quotient arrow. -/
theorem executionOfEq_mapPath {P Q : FiniteDiagramPresentation.{u}} (h : P = Q)
    {x y : P.Vertex} (p : Quiver.Path x y) :
    HEq ((executionOfEq h).functor.map ((Quotient.functor P.NamedRelation).map p))
      ((Quotient.functor Q.NamedRelation).map ((quiverOfEq h).mapPath p)) := by
  cases h
  exact heq_of_eq (congrArg ((Quotient.functor P.NamedRelation).map)
    (Prefunctor.mapPath_id p)).symm

/-- The original quotient functor commutes with the original common-shape identification on the whole category. -/
theorem quotient_executionOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q) :
    Quotient.functor P.NamedRelation ⋙ (executionOfEq h).functor =
      pathsOfEq h ⋙ Quotient.functor Q.NamedRelation := by
  cases h
  rfl

/-- Any original generator action reads along the common shape before or after its full path lift. -/
theorem lift_quiverOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q)
    {C : Type v} [Category.{w} C] (G : Q.Vertex ⥤q C) :
    Paths.lift (quiverOfEq h ⋙q G) = pathsOfEq h ⋙ Paths.lift G := by
  cases h
  rfl

/-- The target restriction used in the comparison constructor is the original whole target diagram on a common shape, for all original relation witnesses. -/
theorem descend_quiverOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q)
    {C : Type v} [Category.{w} C] (G : Q.Vertex ⥤q C)
    (hG : Q.RespectsRelations (Paths.lift G))
    (hF : P.RespectsRelations (Paths.lift (quiverOfEq h ⋙q G))) :
    P.descend (Paths.lift (quiverOfEq h ⋙q G)) hF =
      (executionOfEq h).functor ⋙ Q.descend (Paths.lift G) hG := by
  cases h
  rfl

/-- Original target named relations remain original relations under the common-shape identification, before any model or pseudofunctor is instantiated. -/
theorem respectsRelations_quiverOfEq {P Q : FiniteDiagramPresentation.{u}} (h : P = Q)
    {C : Type v} [Category.{w} C] (G : Q.Vertex ⥤q C)
    (hG : Q.RespectsRelations (Paths.lift G)) :
    P.RespectsRelations (Paths.lift (quiverOfEq h ⋙q G)) := by
  cases h
  exact hG

/-- Composition of original common-shape identifications is the composition of their original generator actions. -/
theorem quiverOfEq_trans {P Q S : FiniteDiagramPresentation.{u}} (h : P = Q) (g : Q = S) :
    quiverOfEq (h.trans g) = quiverOfEq h ⋙q quiverOfEq g := by
  cases h
  cases g
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateCommonShape

namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X}

/-- The original common-shape equality and the original target Laws generate hTarget; no completed relation certificate is an additional input. -/
theorem polynomialCandidateTargetRelations_of_commonShape (h : P.shape = Q.shape)
    (E : PolynomialCandidateLocalDiagram Q cover) (lawE : E.Laws) :
    P.shape.RespectsRelations
      (Paths.lift (PolynomialCandidateCommonShape.quiverOfEq h ⋙q E.descendedEdges lawE)) :=
  PolynomialCandidateCommonShape.respectsRelations_quiverOfEq h (E.descendedEdges lawE)
    (E.descendedPaths_respectsRelations lawE)

/-- The actual target used by the local/global Hom consumer is the full original E diagram read on the common shape. -/
theorem polynomialCandidateTargetDiagram_of_commonShape (h : P.shape = Q.shape)
    (E : PolynomialCandidateLocalDiagram Q cover) (lawE : E.Laws) :
    P.shape.descend
        (Paths.lift (PolynomialCandidateCommonShape.quiverOfEq h ⋙q E.descendedEdges lawE))
        (polynomialCandidateTargetRelations_of_commonShape h E lawE) =
      (PolynomialCandidateCommonShape.executionOfEq h).functor ⋙ E.descendedDiagram lawE :=
  PolynomialCandidateCommonShape.descend_quiverOfEq h (E.descendedEdges lawE)
    (E.descendedPaths_respectsRelations lawE) (polynomialCandidateTargetRelations_of_commonShape h E lawE)

end SHIGURE.ConstrainedChanges
