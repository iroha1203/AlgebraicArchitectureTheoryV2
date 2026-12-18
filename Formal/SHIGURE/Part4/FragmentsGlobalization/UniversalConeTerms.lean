import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Single

/-! # The mapping cone on a map between single objects

Cone API for Proposition 13.7(4). The polynomial case of Appendix
C.1 reduces the absolute terms to single objects. Only an abelian
category and a map are needed for the degree calculations here.

## Implementation notes

Use the actual cone injections, projections and differential. Checking
the two nonzero terms alone would not determine the sign in the square.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
namespace SingleCone
variable {C : Type u} [Category.{v} C] [Abelian C] {M N : C} (f : M ⟶ N)

/-- Put the input map in degree zero. -/
abbrev atZero := (single C (ComplexShape.up ℤ) 0).map f

/-- The actual mathlib cone on the concentrated map. -/
abbrev cone := mappingCone (atZero f)

/-- No other degrees occur in this cone. -/
theorem outside (i : ℤ) (h : i ≠ -1) (k : i ≠ 0) : IsZero ((cone f).X i) := by
  rw [IsZero.iff_id_eq_zero,← mappingCone.id_X (atZero f) i (i+1) rfl]
  rw [(isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i+1) (by omega)).eq_of_src
    ((mappingCone.inl (atZero f)).v _ _ _) 0,
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 N i k).eq_of_src
      ((mappingCone.inr (atZero f)).f i) 0,comp_zero,comp_zero,add_zero]

/-- The left injection is an isomorphism at degree minus one. -/
def left : ((single C (ComplexShape.up ℤ) 0).obj M).X 0 ≅ (cone f).X (-1) where
  hom := (mappingCone.inl (atZero f)).v 0 (-1) rfl
  inv := (mappingCone.fst (atZero f)).1.v (-1) 0 rfl
  hom_inv_id := mappingCone.inl_v_fst_v _ _ _ _
  inv_hom_id := by
    have e := mappingCone.id_X (atZero f) (-1) 0 rfl
    rw [(isZero_single_obj_X (ComplexShape.up ℤ) 0 N (-1) (by decide)).eq_of_src
      ((mappingCone.inr (atZero f)).f (-1)) 0,comp_zero,add_zero] at e
    exact e

/-- The right injection is an isomorphism at degree zero. -/
def right : ((single C (ComplexShape.up ℤ) 0).obj N).X 0 ≅ (cone f).X 0 where
  hom := (mappingCone.inr (atZero f)).f 0
  inv := (mappingCone.snd (atZero f)).v 0 0 rfl
  hom_inv_id := mappingCone.inr_f_snd_v _ _
  inv_hom_id := by
    have e := mappingCone.id_X (atZero f) 0 1 rfl
    rw [(isZero_single_obj_X (ComplexShape.up ℤ) 0 M 1 (by decide)).eq_of_src
      ((mappingCone.inl (atZero f)).v _ _ _) 0,comp_zero,zero_add] at e
    exact e

/-- The forward map at degree zero is the canonical cone inclusion. -/
theorem right_hom : (right f).hom = (mappingCone.inr (atZero f)).f 0 := rfl

end SingleCone

end SHIGURE.Universal
