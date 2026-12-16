import Formal.SHIGURE.Part4.DoubleDescent.TensorGridFaces

/-! # Marked comparison for the two orders of Theorem 10.6

## Implementation notes

Use the coefficient-first restriction functor to state both local
markings. For declaration-first descent the second marking is preceded
by precisely the comparison of restrictions on each cell. This fixes
the direction of the comparison and lets us compare fixed global
trivializations without introducing a second global representative.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)
open Reconstruction

/-- First recover the coefficient families at each declaration piece. -/
def CU (X : Double C K) : Lift (coeffStage C K).restrict X :=
  (coeffStage C K).recover X

/-- First recover the declaration families at each coefficient chart. -/
def UC (X : Double C K) : Lift (coeffStage C K).restrict X :=
  (faces C K).recover X

attribute [local instance] restrict_equiv

/-- The comparison in the direction of Theorem 10.6, natural for every local map. -/
def xi : functor (UC C K) ≅ functor (CU C K) :=
  comparison (UC C K) (CU C K)

/-- Recover exactly the prescribed identification on each chart. -/
theorem xi_formula (X : Double C K) :
    (coeffStage C K).restrict.map ((xi C K).hom.app X) =
      (UC C K X).localIso.hom ≫ (CU C K X).localIso.inv :=
  comparison_formula (UC C K) (CU C K) X

/-- Uniqueness only requires testing the local family of structure maps. -/
theorem unique (X : Double C K) :
    ∃! g : (UC C K X).obj ≅ (CU C K X).obj,
      ((coeffStage C K).restrict.map g.hom).hom.app ≫ (CU C K X).localIso.hom.hom.app =
        (UC C K X).localIso.hom.hom.app := by
  let F := (grid C K).localFamily (horizontal C K) (vertical C K)
  refine ⟨(xi C K).app X, congrArg F.map ((UC C K X).xi_comm (CU C K X)), ?_⟩
  intro g h
  exact Iso.ext ((UC C K X).xi_unique (CU C K X) g.hom (F.map_injective h))

/-- A fixed trivialization retains its prescribed target under the comparison. -/
theorem fixed {X : Double C K} {B : Whole S U}
    (α : X ≅ (coeffStage C K).restrict.obj B) :
    (xi C K).hom.app X ≫ ((CU C K X).trivialization α).hom =
      ((UC C K X).trivialization α).hom :=
  comparison_fixed (UC C K) (CU C K) α

end SHIGURE.TensorGrid
