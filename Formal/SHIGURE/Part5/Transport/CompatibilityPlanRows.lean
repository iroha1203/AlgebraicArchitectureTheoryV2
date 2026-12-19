import Formal.SHIGURE.Part5.Transport.CompatibilityPlanProjection
import Formal.SHIGURE.Part5.Transport.CompatibilityRecover
import Formal.SHIGURE.Part5.Transport.CompatibilityPlanVertex
import Formal.SHIGURE.Part5.Transport.CompatibilityKeep

/-!
# 構成14.10c　第8章の実際の制限後の図式との一致

## Implementation notes

同じ原始表示・宣言・理論翻訳を指定した部分では、状態射を含む制限図式が第8章のものと一致する。
対応条件には宣言の支持と翻訳の一致だけを用い、制限された状態射の一致を仮定しない。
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
/-- 図式の理論への射影は指定した基底に等しい。 -/
theorem projection {B : J ⥤ PolynomialTheory.{u}} (X : Row R B) :
    diagram X ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) = B := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact X.over f

variable {K : Type*} [Category K] (i : K ⥤ P.shape.Execution) (l : K ⥤ J)

/-- 元の記録上の宣言と代表の一致から、保持した部分図式で実際の状態写像まで復元する。 -/
theorem plan_rows (C : D.ClosedContextFamily) (X : Row R (original D))
    (e : l ⋙ diagram X = (i ⋙ Constraint.diagram P x) ⋙ byName R)
    (p : ∀ j, D.presentation (l.obj j) = diagramPresentation (P.spec x.1) (atVertex x (i.obj j)))
    (q : ∀ j, HEq (C.val (l.obj j)) ((A.atIndex x.1).names (atVertex x (i.obj j))))
    (o : ∀ {j m : K} (f : j ⟶ m),
      Origin (A.atIndex x.1) (P.same x.1) (i.map f)
      (B := D.presentation (l.obj j)) (E := D.presentation (l.obj m))
      (D.rep (l.map f))) :
    l ⋙ diagram (cut D C X) = i ⋙ Constraint.diagram (smaller A) ((narrow A R).obj x) := by
  have t := plan_projection D A x i l C p q o
  have u := (congrArg (fun T => l ⋙ T) (projection (cut D C X))).trans t
  refine recover (G := l ⋙ diagram (cut D C X))
    (Z := i ⋙ Constraint.diagram (smaller A) ((narrow A R).obj x)) e u
    (fun j => cutPoint D C X (l.obj j)) (fun j L _ _ => External.includePoint A x L (i.obj j))
    (fun j L _ _ => External.includePoint_injective A x L (i.obj j))
    (fun {_ _} f => cut_keep D C X (l.map f))
    (fun {_ _} f L _ _ => External.includePoint_path A x L (i.map f)) ?_
  intro j
  exact plan_vertex A x (i.obj j) (B := X.model (l.obj j)) (p j) (q j)
    (congrArg (fun T => T.obj j) e)

end SHIGURE.Transport.Constraint.Compatibility.Supported
