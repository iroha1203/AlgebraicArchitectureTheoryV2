import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalData

/-! # The Čech double complex of a diagram of internal complexes

## Implementation notes

Keep a functor to the category of cochain complexes so that the given
internal differentials and the maps to all the pieces remain available
in (12.3). Starting only from the maps on cohomology would lose both
the cochain representatives and the reidentifications on overlaps.
-/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}


/-- A presheaf of complexes on the intersection diagram with actual
restrictions from the ambient complex. The cover indices are small,
as one can always label a finite ordered cover by an initial segment. -/
structure Atlas (U : I → Set X) (K : CochainComplex Ab.{w} ℕ) where
  /-- The internal complexes on intersections and their restriction maps. -/
  pieces : (Region U)ᵒᵖ ⥤ CochainComplex Ab.{w} ℕ
  /-- Restriction of the global complex. -/
  cut : ∀ B, K ⟶ pieces.obj (op B)
  /-- Further restriction agrees with the global projection. -/
  natural : ∀ {B C : Region U} (h : B ≤ C),
    cut C ≫ pieces.map (homOfLE h).op = cut B

namespace Atlas
variable (A : Atlas U K)

/-- The actual coefficient groups in a fixed internal degree. -/
def row (q : ℕ) : Coeff.{0,v,w} U where
  obj B := (A.pieces.obj B).X q
  map f := (A.pieces.map f).f q
  map_id B := by rw [A.pieces.map_id]; rfl
  map_comp f g := by rw [A.pieces.map_comp]; rfl

/-- Internal differential as a transformation of coefficient presheaves. -/
def vertical (q : ℕ) : A.row q ⟶ A.row (q+1) where
  app B := (A.pieces.obj B).d q (q+1)
  naturality _ _ f := (A.pieces.map f).comm q (q+1)

/-- The two commuting differentials prior to the sign in the totalization. -/
def grid : Grid.{w} where
  X p q := AddCommGrpCat.of (Cochains (A.row q) p)
  h p q := delta (A.row q) p
  v p q := act (A.vertical q) p
  hh _ _ := twice _
  vv p q x := by
    funext s
    exact ConcreteCategory.congr_hom
      ((A.pieces.obj (op (overlap U s))).d_comp_d q (q+1) (q+2)) (x s)
  hv _ q := delta_act (A.vertical q)

end Atlas

end SHIGURE.Cech
