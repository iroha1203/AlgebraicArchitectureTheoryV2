import Formal.SHIGURE.Part5.Transport.CompatibilityEndpointRow
import Formal.SHIGURE.Part5.Transport.CompatibilityInputPlan

/-!
# 構成14.10c　第8章の同じ記録を二段で制限した場合の端点

## Implementation notes

同じ原始表示での保持を辺ごとに許容記録に戻す。交換の段階ごとの等式を用い、
最後の頂点比較は既存の係数関手が与えるものに一致する。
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
variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
  {P : Input k} (A : Plan P) (x : Admitted P R)
  (X : Row R (original D)) {W U : D.ClosedContextFamily}

/-- 原始表示から二段の制限を行った後の係数変更。 -/
theorem via_cut (h : W ≤ U) (b : R →+* S) :
    diagram (further D h (cut D U X)) ⋙ totalFunctor b =
      diagram (cut D W (changeRing b X)) :=
  (changeRing_diagram b (further D h (cut D U X))).symm.trans
    (congrArg diagram ((further_change D b h (cut D U X)).trans
      ((congrArg (further D h) (cut_change D b U X)).trans
        (cut_further D h (changeRing b X)))))

/-- 第8章の制限後の許容記録で、二段の制限を通して比較する始域を同定する。 -/
theorem endpoint_source (D : SetTheory.ChosenInterpretations.{u} P.shape.Execution)
    [∀ i, IsEmpty (D.presentation i).signature.Rel]
    [∀ i, IsEmpty (D.presentation i).signature.Partial]
    (X : Row R (original D)) {W U : D.ClosedContextFamily} (h : W ≤ U)
    (a : diagram X = Constraint.diagram P (modelOf x) ⋙ byName R)
    (p : ∀ j, D.presentation j =
      diagramPresentation (P.spec (modelOf x).1) (atVertex (modelOf x) j))
    (q : ∀ j, HEq (W.val j) ((A.atIndex (modelOf x).1).names (atVertex (modelOf x) j)))
    (t : chosenTheory D W =
      Constraint.diagram (smaller A) ((narrow A R).obj (modelOf x)) ⋙
        Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R))
    : diagram (further D h (cut D U X)) = (Constraint.all (smaller A) R).obj (chosenRecord A x) := by
  let I := 𝟭 P.shape.Execution
  have a' := (CategoryTheory.Functor.id_comp (diagram X)).trans
    (a.trans (congrArg (fun T => T ⋙ byName R)
      (CategoryTheory.Functor.id_comp (Constraint.diagram P (modelOf x))).symm))
  have t' := (CategoryTheory.Functor.id_comp (chosenTheory D W)).trans
    (t.trans (congrArg (fun T => T ⋙ Pseudofunctor.CoGrothendieck.forget
      (polynomialTotalSemantics R)) (CategoryTheory.Functor.id_comp
        (Constraint.diagram (smaller A) ((narrow A R).obj (modelOf x)))).symm))
  have y := plan_rows D A (modelOf x) I I W X a' p q t'
  have z := admitted_cut A I x
  have z' : (Constraint.select (smaller A) I R).obj (chosenRecord A x) =
      (Constraint.all (smaller A) R).obj (chosenRecord A x) :=
    CategoryTheory.Functor.id_comp ((Constraint.all (smaller A) R).obj (chosenRecord A x))
  exact (congrArg diagram (cut_further D h X)).trans
    ((CategoryTheory.Functor.id_comp _).symm.trans (y.trans (z.trans z')))

/-- 第8章の制限後の許容記録で、二段の比較を貼り合わせた結果を意味射の両端で照合する。 -/
theorem endpoint_plan (D : SetTheory.ChosenInterpretations.{u} P.shape.Execution)
    [∀ i, IsEmpty (D.presentation i).signature.Rel]
    [∀ i, IsEmpty (D.presentation i).signature.Partial]
    (X : Row R (original D)) {W U : D.ClosedContextFamily} (h : W ≤ U)
    (a : diagram X = Constraint.diagram P (modelOf x) ⋙ byName R)
    (p : ∀ j, D.presentation j =
      diagramPresentation (P.spec (modelOf x).1) (atVertex (modelOf x) j))
    (q : ∀ j, HEq (W.val j) ((A.atIndex (modelOf x).1).names (atVertex (modelOf x) j)))
    (t : chosenTheory D W =
      Constraint.diagram (smaller A) ((narrow A R).obj (modelOf x)) ⋙
        Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R))
    (e : P.shape.Edge) (b : R →ₐ[k] S) :
    HEq ((endpoints (smaller A) e b).hom.app (chosenRecord A x)).iso
      (Arrow.isoOfNatIso (eqToIso (via_cut D X h b.toRingHom)).symm (letter (smaller A) e)) := by
  exact endpoint_row (smaller A) e (chosenRecord A x) b
    (Y := diagram (further D h (cut D U X)))
    (G := diagram (cut D W (changeRing b.toRingHom X)))
    (endpoint_source A x D X h a p q t) (via_cut D X h b.toRingHom)

end SHIGURE.Transport.Constraint.Compatibility.Supported
