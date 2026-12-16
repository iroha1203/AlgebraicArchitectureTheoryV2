import Formal.SHIGURE.Part4.Ariadne.RestrictCompletion

/-! # Recovering strict comparisons from Chapter 8 in Proposition 11.5a

## Implementation notes

Equation (8.2) forces the identity at every fixed vertex, including
isolated ones. The subtype of completion morphisms therefore only
imposes the kernel condition. Requiring identity components separately
would hide the role of the fixed identification in this recovery.
-/

noncomputable section
namespace SHIGURE.Ariadne.Rigid
open CategoryTheory CategoryTheory.Limits ConstrainedChanges
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}

/-- Proposition 11.5a API for `completion`. Evaluating (8.2) at a fixed
vertex gives the identity even before imposing verticality. -/
theorem completion_fixed {A B : Rigid H L S} (h : L.P.Fixed H)
    (f : A.completion h ⟶ B.completion h) (x : L.P.Point) :
    f.fst.iso.hom.app (Shape.vertex K x.val) = 𝟙 (X x.val) := by
  have eqn : f.fst.iso.hom.app (Shape.vertex K x.val) ≫
      (B.identification h).hom.app (Shape.vertex L.P.skeleton x) =
      (A.identification h).hom.app (Shape.vertex L.P.skeleton x) :=
    NatTrans.congr_app (congrArg Iso.hom (diagramCompletion_comparison _ _ f))
      (Shape.vertex L.P.skeleton x)
  rw [B.identification_app, A.identification_app] at eqn
  exact (Category.comp_id _).symm.trans eqn

/-- Recover a strict comparison in Proposition 11.5a from a Chapter 8
morphism whose components lie in the projection kernels. -/
def ofCompletionHom {A B : Rigid H L S} (h : L.P.Fixed H)
    (f : A.completion h ⟶ B.completion h)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    RigidIso A B where
  iso := f.fst.iso
  vertical := v
  fixed x hx := completion_fixed h f ⟨x, hx⟩

/-- Proposition 11.5a, strict comparisons. The completion functor realizes
precisely all Chapter 8 morphisms with vertex components over identities. -/
def completionHomEquiv (A B : Rigid H L S) (h : L.P.Fixed H) :
    {f : A.completion h ⟶ B.completion h //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} ≃ (A ⟶ B) where
  toFun f := ofCompletionHom h f.val f.property
  invFun f := ⟨(completionFunctor H L S h).map f, f.vertical⟩
  left_inv _ := Subtype.ext (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _))
  right_inv _ := RigidIso.ext rfl

end SHIGURE.Ariadne.Rigid
