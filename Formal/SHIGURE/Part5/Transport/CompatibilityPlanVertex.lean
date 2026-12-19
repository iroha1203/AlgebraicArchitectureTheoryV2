import Formal.SHIGURE.Part5.Transport.CompatibilityVertexLink
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalPaths

/-!
# 構成14.10c　指定した記録の保持点への接続

## Implementation notes

実行圏の頂点を第8章の元の形に戻し、制限モデルの各点の移送式をその頂点で読む。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
open Restriction
variable {k : Type u} [CommRing k] [Algebra k R] {P : Input k} (A : Plan P)
  (x : Native P R)
/-- 共通の実行圏から元の入力の頂点を取り出す。 -/
def atVertex (v : P.shape.Execution) : (P.spec x.1).shape.Vertex :=
  cast (congrArg FiniteDiagramPresentation.Vertex (P.same x.1).symm) v.as

/-- 対応する頂点に対して、第8章で指定された保持点の包含を回収する。 -/
theorem plan_vertex (v : P.shape.Execution)
    {Q : PrimitivePresentation.{u}} [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    {V : DeclarationContext Q} {B : NaturalModels R Q.theory}
    (p : Q = diagramPresentation (P.spec x.1) (atVertex x v))
    (q : HEq V ((A.atIndex x.1).names (atVertex x v)))
    (e : ambient Q B = named ((Constraint.diagram P x).obj v)) :
    ∃ m : retained V B = (Constraint.diagram (smaller A) ((narrow A R).obj x)).obj v,
      ∀ (L : Type u) [CommRing L] [Algebra R L] z,
        External.includePoint A x L v (PolynomialIndexedPoints.map L (eqToHom m) z) =
          PolynomialIndexedPoints.map L (eqToHom e) (inc V B L z) :=
  vertex_link x.2 ((A.atIndex x.1).names (atVertex x v)) p q e
    (originalTotalAtShape_eq (P.spec x.1) P.shape (P.same x.1) x.2 v.as)
    (contextTotalAtShape_eq (P.spec x.1) (A.atIndex x.1).names (A.atIndex x.1).trees
      (A.atIndex x.1).closed (A.atIndex x.1).sorts (A.atIndex x.1).totals
      (A.atIndex x.1).quantities (A.atIndex x.1).extra (A.atIndex x.1).units
      P.shape (P.same x.1) x.2 v.as)

end SHIGURE.Transport.Constraint.Compatibility.Supported
