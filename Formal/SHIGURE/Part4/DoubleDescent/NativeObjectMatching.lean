import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectOverlap

/-! # The strict matching family underlying native descent in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)
  {W : DeclarationContext P} {i j : cover.Index} (a : W ≤ cover.piece i)
  (b : W ≤ cover.piece j)

/-- On any common context the aligned local models are equal. -/
theorem aligned_eq :
    (aligned cover A j).restrict b = (aligned cover A i).restrict a :=
  strict_eq (across cover A a b) (same_sort cover A a b) (across_sort cover A a b)

/-- The original overlap square commutes with the strict comparison. -/
theorem aligned_square :
    (DeclarationContext.res b).map (chart cover A j).hom ≫ (A.iso i j a b).hom =
      eqToHom (aligned_eq cover A a b) ≫ (DeclarationContext.res a).map (chart cover A i).hom := by
  have h := strict_hom (across cover A a b) (aligned_eq cover A a b)
    (same_sort cover A a b) (across_sort cover A a b)
  rw [← h]
  simp [across_hom]
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- The hypotheses of Chapter 3 now hold for objects. -/
def matching : Match cover.piece where
  pieceModel := aligned cover A
  overlap_eq i j := aligned_eq cover A (overlapRight cover.piece i j) (overlapLeft cover.piece i j)

/-- The global model of Theorem 10.3 obtained by strict assembly after transport. -/
def global : Models U := (matching cover A).glue cover

/-- Each restriction is the model transported to the chosen carriers. -/
theorem global_piece (i : cover.Index) :
    (global cover A).restrict (cover.subset i) = aligned cover A i :=
  (matching cover A).glue_restrict cover i

/-- The recovered identification on the original patch. -/
def localIso (i : cover.Index) :
    (global cover A).restrict (cover.subset i) ≅ pieceModel cover A i :=
  eqToIso (global_piece cover A i) ≪≫ chart cover A i

/-- Forward comparison between a global restriction and the specified model. -/
theorem localIso_hom (i : cover.Index) :
    (localIso cover A i).hom = eqToHom (global_piece cover A i) ≫ (chart cover A i).hom := rfl

end SHIGURE.Inclusion.Native
