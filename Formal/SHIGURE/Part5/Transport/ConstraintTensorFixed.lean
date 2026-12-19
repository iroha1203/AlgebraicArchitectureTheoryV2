import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelected
import Formal.SHIGURE.Part5.Transport.CompatibilityInputImage

/-!
# 構成14.10c　テンソル記録と固定部分上の任意の同定

## Implementation notes

選択した図式を元の表示で読み直し、指定された同定を同じ固定先のまま制限する。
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
open CategoryTheory.Functor
universe v w
variable {K : Type v} [Category.{w} K] (D : SetTheory.ChosenInterpretations.{u} (Sides K))
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (i : K ⥤ P.shape.Execution) {d : K ⥤ TotalCategory (polynomialTotalSemantics R)}
  (α : (Constraint.select (input P) i R).obj x ≅ d)

/-- 同じ固定先へ、始域の表示を元の記録で揃えた同定。 -/
def onUnderlying : (Constraint.select P i R).obj (unmark x) ≅ d :=
  (eqToIso (chosen_diagram x i)).symm ≪≫ α

/-- 同型とその逆による往復。 -/
private theorem cancel_start {B : Type*} [Category B] {u v w : B} (f : u ≅ v) (g : u ≅ w) :
    f ≪≫ f.symm ≪≫ g = g := by simp

/-- 始域の同定を戻せば指定した同定そのものを得る。 -/
theorem onUnderlying_eq :
    eqToIso (chosen_diagram x i) ≪≫ onUnderlying x i α = α :=
  cancel_start (eqToIso (chosen_diagram x i)) α

variable (h : theory (both (onUnderlying x i α)) = original D)
  (C : D.ClosedContextFamily)
  (p : ∀ j, D.presentation ((side false).obj j) =
      diagramPresentation (P.spec (modelOf (unmark x)).1) (atVertex (modelOf (unmark x)) (i.obj j)))
  (q : ∀ j, HEq (C.val ((side false).obj j))
      ((A.atIndex (modelOf (unmark x)).1).names (atVertex (modelOf (unmark x)) (i.obj j))))
  (o : ∀ {j m : K} (f : j ⟶ m),
      Origin (A.atIndex (modelOf (unmark x)).1) (P.same (modelOf (unmark x)).1) (i.map f)
      (B := D.presentation ((side false).obj j))
      (E := D.presentation ((side false).obj m)) (D.rep ((side false).map f)))

include p q o in
/-- 制限後のテンソル記録における実際の固定部分の回収。 -/
theorem fixed_source :
    side false ⋙ Compatibility.Supported.diagram
        (Compatibility.Supported.cut D C (inputRow D i (onUnderlying x i α) h)) =
      (Constraint.select (input (smaller A)) i R).obj (reduced A x) :=
  (input_plan D A i (onUnderlying x i α) h C p q o).trans (chosen_reduced A x i).symm


/-- 制限された同定の係数変更は両側を係数変更してから制限した同定に一致する。 -/
theorem fixed_image (b : R →ₐ[k] S) :
    let X := inputRow D i (onUnderlying x i α) h
    let m := fixed_source A x D i α h C p q o
    let β := (eqToIso m).symm ≪≫ across
      (Compatibility.Supported.diagram (Compatibility.Supported.cut D C X))
    HEq ((selectIso (input (smaller A)) i b).app (reduced A x) ≪≫
      isoWhiskerRight β (totalFunctor b.toRingHom))
      (across (Compatibility.Supported.diagram
        (Compatibility.Supported.cut D C (changeRing b.toRingHom X)))) := by
  let X := inputRow D i (onUnderlying x i α) h
  exact selected_image (P := input (smaller A)) i (reduced A x) b
    (F := Compatibility.Supported.diagram (Compatibility.Supported.cut D C X))
    (G := Compatibility.Supported.diagram (Compatibility.Supported.cut D C (changeRing b.toRingHom X)))
    (fixed_source A x D i α h C p q o)
    ((changeRing_diagram b.toRingHom (Compatibility.Supported.cut D C X)).symm.trans
      (congrArg Compatibility.Supported.diagram (cut_change D b.toRingHom C X)))

end Tensor
end SHIGURE.Transport.Constraint
