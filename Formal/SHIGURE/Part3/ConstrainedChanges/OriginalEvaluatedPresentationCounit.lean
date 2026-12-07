import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointCellCoherence

/-! # Coefficient naturality of the original evaluated presentation counit -/

universe b hb p hp u v q hq d hd
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B]
  {P : Pseudofunctor (LocallyDiscrete B) Cat.{hp,p}}
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {Q : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q}}
  (D : B → Cat.{hd,d}) (e : ∀ S, (D S : Type _) ≌ (F.obj (.mk S) : Type _))
  (before : FamilyComparison P F) (after : FamilyComparison F Q)

private abbrev originalPresentationComposite :=
  (equivalentFiberRestoration F D e).comp (equivalentFiberEvaluation F D e)

/-- Pasting two original display changes cancels their common presentation
at exactly the same original evaluated record. -/
def originalEvaluatedPresentationCounit (S : B) :
    ((before.comp (originalPresentationComposite F D e)).comp after).app S ≅
      ((before.comp (FamilyComparison.identity F)).comp after).app S :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (before.app S) (e S).counitIso) (after.app S)

/-- This same cancellation is a coefficient modification, by the existing
original reader counit and both genuine input family comparisons. -/
theorem originalEvaluatedPresentationCounit_naturality {S T : B} (f : S ⟶ T)
    (x : P.obj (.mk S)) :
    (((before.comp (originalPresentationComposite F D e)).comp after).naturality f).hom.app x ≫
        (Q.map f.toLoc).toFunctor.map
          ((originalEvaluatedPresentationCounit F D e before after S).hom.app x) =
      (originalEvaluatedPresentationCounit F D e before after T).hom.app
          ((P.map f.toLoc).toFunctor.obj x) ≫
        (((before.comp (FamilyComparison.identity F)).comp after).naturality f).hom.app x :=
  originalDiagramCell_whiskerRight
    (before.comp (originalPresentationComposite F D e))
    (before.comp (FamilyComparison.identity F)) after
    (fun S => Functor.isoWhiskerLeft (before.app S) (e S).counitIso)
    (fun {_ _} g y => originalDiagramCell_whiskerLeft before
      (originalPresentationComposite F D e) (FamilyComparison.identity F)
      (fun S => (e S).counitIso) (fun {_ _} h z =>
        originalDiagramReaderCounit_naturality F D e h z) g y) f x

end SHIGURE.ConstrainedChanges
end
