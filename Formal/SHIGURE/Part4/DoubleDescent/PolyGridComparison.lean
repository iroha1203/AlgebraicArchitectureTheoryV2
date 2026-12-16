import Formal.SHIGURE.Part4.DoubleDescent.PolyGridFaces

/-! # Marked comparison for the two orders of Theorem 10.6

## Implementation notes

Use the coefficient-first restriction functor to state both local
markings. For declaration-first descent the second marking is preceded
by precisely the comparison of restrictions on each cell. This fixes
the direction of the comparison and lets us compare fixed global
trivializations without introducing a second global representative.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)
open Reconstruction

/-- First recover the coefficient families at each declaration piece. -/
def CU (X : Double C r b K) : Lift (coeffStage C r b K).restrict X :=
  (coeffStage C r b K).recover X

/-- First recover the declaration families at each coefficient chart. -/
def UC (X : Double C r b K) : Lift (coeffStage C r b K).restrict X :=
  (faces C r b K).recover X

attribute [local instance] restrict_equiv

/-- The comparison in the direction of Theorem 10.6, natural for every local map. -/
def xi : functor (UC C r b K) ≅ functor (CU C r b K) :=
  comparison (UC C r b K) (CU C r b K)

/-- Recover exactly the prescribed identification on each chart. -/
theorem xi_formula (X : Double C r b K) :
    (coeffStage C r b K).restrict.map ((xi C r b K).hom.app X) =
      (UC C r b K X).localIso.hom ≫ (CU C r b K X).localIso.inv :=
  comparison_formula (UC C r b K) (CU C r b K) X

/-- Uniqueness only requires testing the local family of structure maps. -/
theorem unique (X : Double C r b K) :
    ∃! g : (UC C r b K X).obj ≅ (CU C r b K X).obj,
      ((coeffStage C r b K).restrict.map g.hom).hom.app ≫ (CU C r b K X).localIso.hom.hom.app =
        (UC C r b K X).localIso.hom.hom.app := by
  let F := (grid C r b K).localFamily (horizontal C r b K) (vertical C r b K)
  refine ⟨(xi C r b K).app X, congrArg F.map ((UC C r b K X).xi_comm (CU C r b K X)), ?_⟩
  intro g h
  exact Iso.ext ((UC C r b K X).xi_unique (CU C r b K X) g.hom (F.map_injective h))

/-- A fixed trivialization retains its prescribed target under the comparison. -/
theorem fixed {X : Double C r b K} {B : Whole r b S U}
    (α : X ≅ (coeffStage C r b K).restrict.obj B) :
    (xi C r b K).hom.app X ≫ ((CU C r b K X).trivialization α).hom =
      ((UC C r b K X).trivialization α).hom :=
  comparison_fixed (UC C r b K) (CU C r b K) α

end SHIGURE.PolyGrid
