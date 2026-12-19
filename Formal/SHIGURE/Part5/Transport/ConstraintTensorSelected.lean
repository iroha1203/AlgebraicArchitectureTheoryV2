import Formal.SHIGURE.Part5.Transport.ConstraintTensorDiagram
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelect
import Formal.SHIGURE.Part5.Transport.CompatibilityInputPlan

/-!
# 構成14.10c　許容記録からの宣言制限と固定部分の選択

## Implementation notes

テンソル制約を忘れた第8章の正規形と全実行図式を照合してから、固定部分を選ぶ。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor
variable [Algebra k R] [Algebra k S] [Algebra k U]
open Restriction (Plan smaller)
open Compatibility.Supported
open PolynomialIndexedPoints
open ContextFamilies
variable {P : Input k} (A : Plan P) (x : Admitted (input P) R)

/-- 元の多項式記録に戻した許容記録。 -/
def unmark {P : Input k} (y : Admitted (input P) R) : Admitted P R :=
  ⟨underlying P ((Constraint.forget (input P) R).obj y),checked P _⟩

/-- 元の表示における宣言制限をテンソル条件の下で行った許容記録。 -/
def reduced : Admitted (input (smaller A)) R :=
  ⟨(Tensor.select A R).obj ((Constraint.forget (input P) R).obj x),checked _ _⟩

/-- 固定先との同定を運ぶための全実行図式の照合。 -/
theorem full_diagram :
    (Constraint.all (input P) R).obj x = (Constraint.all P R).obj (unmark x) :=
  diagram_underlying P ((Constraint.forget (input P) R).obj x)

/-- 宣言制限後の全実行図式は実際の多項式記録での制限に一致する。 -/
theorem reduced_diagram :
    (Constraint.all (input (smaller A)) R).obj (reduced A x) =
      (Constraint.all (smaller A) R).obj (chosenRecord A (unmark x)) :=
  full_diagram (reduced A x)

universe v w
variable {K : Type v} [Category.{w} K] (i : K ⥤ P.shape.Execution)

/-- 固定部分での元の同定の始域の一致。 -/
theorem chosen_diagram :
    (Constraint.select (input P) i R).obj x = (Constraint.select P i R).obj (unmark x) :=
  congrArg (fun F => i ⋙ F) (full_diagram x)

/-- 制限後の固定部分の同定に用いる図式。 -/
theorem chosen_reduced :
    (Constraint.select (input (smaller A)) i R).obj (reduced A x) =
      (Constraint.select (smaller A) i R).obj (chosenRecord A (unmark x)) :=
  congrArg (fun F => i ⋙ F) (reduced_diagram A x)


end Tensor
end SHIGURE.Transport.Constraint
