import Formal.SHIGURE.Part5.Transport.CompatibilityPlanRows
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedInput
import Formal.SHIGURE.Part5.Transport.CompatibilityRepresentatives
import Formal.SHIGURE.Part5.Transport.CompatibilityContext

/-!
# 構成14.10c　許容記録の実際の制限における固定同定

## Implementation notes

構成7.5で選ぶ代表を許容記録と同じ原始表示・宣言・翻訳に揃える。固定先には延長を課さない。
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
variable {K : Type v} [Category.{w} K] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable (D : SetTheory.ChosenInterpretations.{u} (Sides K))
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
open CategoryTheory.Functor
open Restriction
variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
  {P : Input k} (A : Plan P) (i : K ⥤ P.shape.Execution)
  {x : Admitted P R} {d : K ⥤ TotalCategory (polynomialTotalSemantics R)}
  (α : (Constraint.select P i R).obj x ≅ d)
  (h : theory (both α) = original D)
  (C : D.ClosedContextFamily)

/-- 許容記録の元の意味図式を定めるモデル。 -/
def modelOf {P : Input k} (x : Admitted P R) : Native P R :=
  (realize P R).obj ((forget P R).obj x)

/-- 第8章の記録の宣言制限を許容記録として読む。 -/
def chosenRecord (x : Admitted P R) : Admitted (smaller A) R :=
  ⟨(Restriction.select A R).obj ((forget P R).obj x), checked (smaller A) _⟩

/-- 同定の左側は許容記録が定める図式に名前を付けたもの。 -/
theorem input_left : side false ⋙ diagram (inputRow D i α h) =
    (i ⋙ Constraint.diagram P (modelOf x)) ⋙ byName R :=
  (congrArg (fun T => side false ⋙ T) (present_diagram D (both α) h)).trans
    (congrArg (fun T => T ⋙ byName R) (both_left α))

/-- 既存の許容記録の制限を実現しても、同じ制限後の意味図式になる。 -/
theorem admitted_cut (x : Admitted P R) :
    i ⋙ Constraint.diagram (smaller A) ((narrow A R).obj (modelOf x)) =
    (Constraint.select (smaller A) i R).obj (chosenRecord A x) := by
  obtain ⟨e,_⟩ := realize_context A R
  exact congrArg (fun T => i ⋙ Constraint.diagram (smaller A) (T.obj ((forget P R).obj x))) e.symm

/-- 実際に選択した許容記録が、制限した固定同定の始域になる。 -/
theorem input_plan
    (p : ∀ j, D.presentation ((side false).obj j) =
      diagramPresentation (P.spec (modelOf x).1) (atVertex (modelOf x) (i.obj j)))
    (q : ∀ j, HEq (C.val ((side false).obj j))
      ((A.atIndex (modelOf x).1).names (atVertex (modelOf x) (i.obj j))))
    (o : ∀ {j m : K} (f : j ⟶ m),
      Origin (A.atIndex (modelOf x).1) (P.same (modelOf x).1) (i.map f)
      (B := D.presentation ((side false).obj j))
      (E := D.presentation ((side false).obj m)) (D.rep ((side false).map f))) :
    side false ⋙ diagram (cut D C (inputRow D i α h)) =
      (Constraint.select (smaller A) i R).obj (chosenRecord A x) :=
  (plan_rows D A (modelOf x) i (side false) C (inputRow D i α h) (input_left D i α h) p q o).trans
    (admitted_cut A i x)

end SHIGURE.Transport.Constraint.Compatibility.Supported
