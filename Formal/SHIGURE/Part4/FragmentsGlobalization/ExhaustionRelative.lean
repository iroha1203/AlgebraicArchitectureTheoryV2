import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionIntegerTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionProjections

/-! # The isomorphism of Construction 13.4 for the original primitive problem -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) (P : Closed K) (H : Frame K R)

/-- The global relative complex of Chapter 11 is canonically the
inverse limit of the closed pieces, including the fixed part. -/
def relativeIso :
    original P H ≅ CountableTower.Tower.limitComplex (piece c P H) (transition c P H) :=
  limitIso (transition c P H) (project c P H)
    (project_transition c P H) (original_recovers c P H)

/-- The isomorphism reads the original cells at every stage. -/
theorem relativeIso_evaluate (a : ℕ) :
    (relativeIso c P H).hom ≫ evaluate (transition c P H) a = project c P H a := by
  rw [relativeIso,limitIso_hom, comparison_evaluate]

/-- Every compatible diagram of maps into the pieces factors uniquely
through the original complex. -/
theorem relative_universal {W : CochainComplex (ModuleCat.{max u v s r t} ℤ) ℤ}
    (f : ∀ a, W ⟶ piece c P H a)
    (h : ∀ a, f (a+1) ≫ transition c P H a = f a) :
    ∃! g : W ⟶ original P H, ∀ a, g ≫ project c P H a = f a := by
  obtain ⟨l,e,u⟩ := universal _ f h
  let d := relativeIso c P H
  refine ⟨l ≫ d.inv,fun a => ?_,fun g hg => ?_⟩
  · rw [← relativeIso_evaluate c P H a, Category.assoc]
    exact (congrArg (l ≫ ·) (d.inv_hom_id_assoc _)).trans (e a)
  · have k := u (g ≫ d.hom) (fun a => by rw [Category.assoc,relativeIso_evaluate,hg])
    rw [← k,Category.assoc,d.hom_inv_id,Category.comp_id]

end SHIGURE.Exhaustion
