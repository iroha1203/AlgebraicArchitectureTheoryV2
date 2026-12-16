import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueLocal
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # Joint supports and effective descent for the restricted models -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
universe r
variable {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P} {J : Type r}
  (L : J → Condition R) (K : DeclarationCover U)
  (joint : SupportCover.Together K (fun j => (L j).refs))

/-- The same restriction, keeping just those structures passing their supported tests. -/
def checkedComparison (joint : SupportCover.Together K (fun j => (L j).refs)) :
    (accepts L U).FullSubcategory ⥤ (acceptsLocally L K).FullSubcategory :=
  TensorLaws.restrict (comparison R K) _ _ (accepts_iff L K joint)

/-- The comparison still reads the original arrows on each patch. -/
theorem checkedComparison_map {A B : (accepts L U).FullSubcategory} (f : A ⟶ B) (i : K.Index) :
    ((checkedComparison L K joint).map f).hom.app i = (res R (K.subset i)).map f.hom := rfl

/-- One-declaration transport and the joint supports suffice for the equivalence. -/
theorem checkedEquivalence (M : Transport R) :
    (checkedComparison L K joint).IsEquivalence := by
  letI := isEquivalence R K M
  exact TensorLaws.restrict_isEquivalence (comparison R K) _ _ (accepts_iff L K joint)
    (locally_of_iso L K)

variable (M : Transport R)

/-- Exactly the supported conditions on the local datum hold on the recovered object. -/
theorem global_iff (D : Inclusion.Data (presheaf R) K.piece)
    (joint : SupportCover.Together K (fun j => (L j).refs)) :
    accepts L U (global R K D M) ↔ acceptsLocally L K D :=
  accepts_iff_of_iso L K joint _ _ (effective R K D M)

/-- The recovered object satisfies the same tests. -/
def checkedGlobal (joint : SupportCover.Together K (fun j => (L j).refs))
    (D : (acceptsLocally L K).FullSubcategory) : (accepts L U).FullSubcategory :=
  ⟨global R K D.obj M, (global_iff L K M D.obj joint).mpr D.property⟩

/-- The comparison for the restricted models retains the original identifications. -/
def checkedEffective (D : (acceptsLocally L K).FullSubcategory) :
    (checkedComparison L K joint).obj (checkedGlobal L K M joint D) ≅ D :=
  ObjectProperty.isoMk _ (effective R K D.obj M)

end SHIGURE.DeclFields
