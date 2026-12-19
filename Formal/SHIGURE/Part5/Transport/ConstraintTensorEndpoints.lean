import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelected
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpointPlan

/-!
# 構成14.10c　宣言制限と意味射の端点比較

## Implementation notes

同じ代表と導出族を保つ二段の制限を意味図式に移し、テンソル記録から実際に得られる端点比較を取り出す。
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

/-- 設定14.9(2)(4) の意味射の両端における標準比較と制限の合成。 -/
theorem endpoint_plan (D : SetTheory.ChosenInterpretations.{u} P.shape.Execution)
    [∀ i, IsEmpty (D.presentation i).signature.Rel]
    [∀ i, IsEmpty (D.presentation i).signature.Partial]
    (X : Row R (original D)) {W U : D.ClosedContextFamily} (h : W ≤ U)
    (a : Compatibility.Supported.diagram X = (Constraint.all (input P) R).obj x ⋙ byName R)
    (p : ∀ j, D.presentation j =
      diagramPresentation (P.spec (modelOf (unmark x)).1) (atVertex (modelOf (unmark x)) j))
    (q : ∀ j, HEq (W.val j) ((A.atIndex (modelOf (unmark x)).1).names
      (atVertex (modelOf (unmark x)) j)))
    (o : ∀ {j m : P.shape.Execution} (f : j ⟶ m),
      Origin (A.atIndex (modelOf (unmark x)).1) (P.same (modelOf (unmark x)).1) f
      (B := D.presentation j) (E := D.presentation m) (D.rep f))
    (e : P.shape.Edge) (b : R →ₐ[k] S) :
    HEq ((endpoints (input (smaller A)) e b).hom.app (reduced A x)).iso
      (Arrow.isoOfNatIso (eqToIso (via_cut D X h b.toRingHom)).symm
        (letter (input (smaller A)) e)) := by
  have y := endpoint_source A (unmark x) D X h
    (a.trans (congrArg (fun F => F ⋙ byName R) (full_diagram x))) p q o
  exact endpoint_row (input (smaller A)) e (reduced A x) b
    (Y := Compatibility.Supported.diagram (further D h (Compatibility.Supported.cut D U X)))
    (G := Compatibility.Supported.diagram (Compatibility.Supported.cut D W (changeRing b.toRingHom X)))
    (y.trans (reduced_diagram A x).symm) (via_cut D X h b.toRingHom)


end Tensor
end SHIGURE.Transport.Constraint
