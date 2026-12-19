import Formal.SHIGURE.Part5.Transport.CompatibilityOriginMap
import Formal.SHIGURE.Part5.Transport.CompatibilityPlanVertex

/-!
# 構成14.10c　指定した宣言と各射の経路から理論図式の一致を導く

## Implementation notes

共通図式形への移送を頂点と射で別々に行い、任意の固定部分で関手としての等式を得る。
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
/-- 代表の始域または終域での理論の一致。 -/
theorem origin_obj {Q : PolynomialDiagramSpec k} (B : Selection Q)
    (y : SemanticDiagram B.spec R) {G : FiniteDiagramPresentation.{u}}
    (same : Q.shape = G) (v : G.Execution) {E : PrimitivePresentation.{u}}
    [IsEmpty E.signature.Rel] [IsEmpty E.signature.Partial] {U : DeclarationContext E}
    (p : E = diagramPresentation Q (startAt (P := Q) same v))
    (q : HEq U (B.names (startAt (P := Q) same v))) :
    keptTheory U = ((run B.spec G same y).obj v).base := by
  subst G E
  obtain rfl := eq_of_heq q
  exact kept_eq B v.as

variable {K : Type*} [Category K] (i : K ⥤ P.shape.Execution) (l : K ⥤ J)

/-- 第8章の意味図式に対する理論側の接続。元の経路と同一視の支持からの帰結。 -/
theorem plan_projection (C : D.ClosedContextFamily)
    (p : ∀ j, D.presentation (l.obj j) = diagramPresentation (P.spec x.1) (atVertex x (i.obj j)))
    (q : ∀ j, HEq (C.val (l.obj j)) ((A.atIndex x.1).names (atVertex x (i.obj j))))
    (o : ∀ {j m : K} (f : j ⟶ m), Origin (A.atIndex x.1) (P.same x.1)
      (i.map f) (B := D.presentation (l.obj j)) (E := D.presentation (l.obj m)) (D.rep (l.map f))) :
    l ⋙ chosenTheory D C = (i ⋙ Constraint.diagram (smaller A) ((narrow A R).obj x)) ⋙
      Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) := by
  let y : SemanticDiagram (A.atIndex x.1).spec R := ((narrow A R).obj x).2
  refine CategoryTheory.Functor.hext ?_ ?_
  · intro j
    exact origin_obj (A.atIndex x.1) y (P.same x.1) (i.obj j) (p j) (q j)
  intro j m f
  exact origin_map (A.atIndex x.1) y (P.same x.1) (i.map f)
    (p j) (p m) (q j) (q m) (C.property.representative (l.map f)) (o f)

end SHIGURE.Transport.Constraint.Compatibility.Supported
