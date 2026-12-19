import Formal.SHIGURE.Part5.Transport.CompatibilityInputPlan

/-!
# 構成14.10c　第8章の実際の制限後の同定に係数変更を施す

## Implementation notes

許容記録の固定同定を第8章の制限後の始域から読み、係数関手の比較成分を合成する。
表示が異なる二経路を、図式の等式から作られた比較を介して同定する。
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


/-- 表示を始域で揃えた後に関手で送っても同じ同定になる。 -/
private theorem push_across {B E : Type*} [Category B] [Category E]
    {X : K ⥤ B} {F : Sides K ⥤ B} (p : side false ⋙ F = X) (T : B ⥤ E) :
    HEq (isoWhiskerRight ((eqToIso p).symm ≪≫ across F) T)
      (isoWhiskerRight (across F) T) := by
  subst X
  apply heq_of_eq
  simp

/-- 等しい図式から読み出す同定の一致。 -/
theorem across_equal {B : Type*} [Category B] {F G : Sides K ⥤ B} (e : F = G) :
    HEq (across F) (across G) := by
  subst G
  rfl

/-- 始域と両側の表示に沿って同定の像を揃える。 -/
theorem selected_image (x : Admitted P R) (b : R →ₐ[k] S)
    {F : Sides K ⥤ TotalCategory (polynomialTotalSemantics R)}
    {G : Sides K ⥤ TotalCategory (polynomialTotalSemantics S)}
    (m : side false ⋙ F = (Constraint.select P i R).obj x)
    (n : F ⋙ totalFunctor b.toRingHom = G) :
    HEq ((selectIso P i b).app x ≪≫ isoWhiskerRight ((eqToIso m).symm ≪≫ across F)
      (totalFunctor b.toRingHom)) (across G) :=
  (fixed_map P i (x := x) ((eqToIso m).symm ≪≫ across F) b).trans
    ((push_across (F := F) m (totalFunctor b.toRingHom)).trans
      ((heq_of_eq (across_map F (totalFunctor b.toRingHom)).symm).trans (across_equal n)))

/-- 制限後の許容記録の実際の端点比較を通しても、係数変更した両側の制限と同定が一致する。 -/
theorem input_admitted
    (p : ∀ j, D.presentation ((side false).obj j) =
      diagramPresentation (P.spec (modelOf x).1) (atVertex (modelOf x) (i.obj j)))
    (q : ∀ j, HEq (C.val ((side false).obj j))
      ((A.atIndex (modelOf x).1).names (atVertex (modelOf x) (i.obj j))))
    (o : ∀ {j m : K} (f : j ⟶ m),
      Origin (A.atIndex (modelOf x).1) (P.same (modelOf x).1) (i.map f)
      (B := D.presentation ((side false).obj j))
      (E := D.presentation ((side false).obj m)) (D.rep ((side false).map f)))
    (b : R →ₐ[k] S) :
    let X := inputRow D i α h
    let m := input_plan D A i α h C p q o
    let β := (eqToIso m).symm ≪≫ across (diagram (cut D C X))
    HEq ((selectIso (smaller A) i b).app (chosenRecord A x) ≪≫
      isoWhiskerRight β (totalFunctor b.toRingHom))
      (across (diagram (cut D C (changeRing b.toRingHom X)))) :=
  selected_image (P := smaller A) i (chosenRecord A x) b
    (F := diagram (cut D C (inputRow D i α h)))
    (G := diagram (cut D C (changeRing b.toRingHom (inputRow D i α h))))
    (input_plan D A i α h C p q o)
    ((changeRing_diagram b.toRingHom (cut D C (inputRow D i α h))).symm.trans
      (congrArg diagram (cut_change D b.toRingHom C (inputRow D i α h))))

end SHIGURE.Transport.Constraint.Compatibility.Supported
