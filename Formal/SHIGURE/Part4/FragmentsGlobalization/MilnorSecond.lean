import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDifference
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProductDifferential

/-! # The second-column cocycle in the sequence of Theorem 13.5

## Implementation notes

Use the second summand of (13.3) with its negative differential.
Its inclusion on closed elements gives the connecting morphism
without first assuming that the ordinary limit computes the derived one.
-/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Insert a product cocycle as the second coordinate of (13.3). -/
def insertSecond (i : ℤ) : Closed (productComplex D r) (i-1) →ₗ[R] Closed (totalComplex D r) i where
  toFun y := ⟨((0 : Terms D r i),y.val), by
    rw [closed_iff]
    exact ⟨map_zero _,(map_zero _).trans
      ((product_closed D r (sub_add_cancel i 1) y.val).mp y.property).symm⟩⟩
  map_add' x y := Subtype.ext (Prod.ext (add_zero _).symm rfl)
  map_smul' a y := Subtype.ext (Prod.ext (smul_zero a).symm rfl)

/-- The inserted class vanishes exactly when it is in the image of
the shift difference on product cohomology. -/
theorem second_zero (i : ℤ) (y : Closed (productComplex D r) (i-1)) :
    project _ i (insertSecond D r i y) = 0 ↔
      ∃ t, homologyMap (phiComplex D r) (i-1) t = project _ _ y := by
  rw [project_zero _ i (i-1) (sub_add_cancel i 1),differential_iff]
  have swap (u v w : Terms D r (i-1)) (h : u - v = w) : u - w = v := by
    rw [← h,sub_sub_cancel]
  constructor
  · rintro ⟨a,b,ha,hb⟩
    let x : Closed (productComplex D r) (i-1) :=
      ⟨a,(product_closed D r (sub_add_cancel i 1) a).mpr ha⟩
    refine ⟨project _ _ x,?_⟩
    rw [project_map,product_eq]
    exact ⟨b,(swap _ _ _ hb).symm⟩
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl⟩ := project_onto _ _ t
    rw [project_map,product_eq] at ht
    obtain ⟨b,hb⟩ := ht
    refine ⟨x.val,b,(product_closed D r (sub_add_cancel i 1) x.val).mp x.property,?_⟩
    exact swap ((degreeTower D r (i-1)).phi x.val) y.val _ hb.symm

end SHIGURE.Milnor
