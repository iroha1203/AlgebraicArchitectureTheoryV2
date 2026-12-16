import Formal.SHIGURE.Part4.DoubleDescent.GridCopyRestriction

/-! # Exchange of the two descents for finite copies in Theorem 10.6

## Implementation notes

The finite declarations and finite native carriers of Section 10.1
give simultaneous splitting through `split_detect`. Comparing choices
of splitting covers would introduce extra identifications. Instead,
compare the marked lifts `copyUC` and `copyCU` in the full subcategory.
The faithful functor to the family of cells detects the marking equation
using the original identifications of the two sheaf reconstructions.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge FiniteCopy Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
variable [Finite U.Retained]
attribute [local instance] restrict_equiv copy_equiv

/-- The comparison of Theorem 10.6 for locally split finite copies is
natural for every compatible family of structure maps of Definition 10.4. -/
def copyXi : functor (copyUC C K) ≅ functor (copyCU C K) :=
  Reconstruction.comparison (copyUC C K) (copyCU C K)

/-- For finite copies the identifications on the cells of Definition 10.4
determine the unique comparison of Theorem 10.6. -/
theorem copy_unique (X : (localSplit C K).FullSubcategory) :
    ∃! g : (copyUC C K X).obj ≅ (copyCU C K X).obj,
      ((copyRestriction C K).map g.hom).hom.hom.app ≫
        (CU C K X.obj).localIso.hom.hom.app = (UC C K X.obj).localIso.hom.hom.app := by
  let F := (localSplit C K).ι ⋙
    (grid C K).localFamily (horizontal C K) (vertical C K)
  refine ⟨(copyXi C K).app X, congrArg F.map
    ((copyUC C K X).xi_comm (copyCU C K X)), ?_⟩
  intro g h
  exact Iso.ext ((copyUC C K X).xi_unique (copyCU C K X) g.hom (F.map_injective h))

/-- The comparison of Theorem 10.6 preserves the given trivialization of
Definition 10.4 with its prescribed finite copying model as target. -/
theorem copy_fixed {X : (localSplit C K).FullSubcategory}
    {B : (split (S := S) (theory U)).FullSubcategory}
    (α : X ≅ (copyRestriction C K).obj B) :
    (copyXi C K).hom.app X ≫ ((copyCU C K X).trivialization α).hom =
      ((copyUC C K X).trivialization α).hom :=
  comparison_fixed (copyUC C K) (copyCU C K) α

/-- Forgetting the splitting condition recovers the primitive sheaf
comparison `xi` of Theorem 10.6 on each finite copying datum. -/
theorem forget_copyXi (X : (localSplit C K).FullSubcategory) :
    (split (S := S) (theory U)).ι.mapIso ((copyXi C K).app X) = (xi C K).app X.obj :=
  letI := restrict_equiv C K
  checked_xi (R := (coeffStage C K).restrict) (split (theory U)) (localSplit C K) (split_detect C K)
    (split_transport C K) (UC C K) (CU C K) X

end SHIGURE.SheafGrid
