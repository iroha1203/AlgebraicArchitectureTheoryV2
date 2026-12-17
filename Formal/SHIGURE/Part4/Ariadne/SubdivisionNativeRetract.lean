import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeCone
import Mathlib.Algebra.Homology.Homotopy

/-! # The homotopy equivalence in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split.Coordinates
open CategoryTheory CategoryTheory.Limits
universe a

variable {X Y Z : CochainComplex Ab.{a} ℕ} (c : Coordinates Z X Y)

/-- Projecting onto a direct summand with contractible complement is a
homotopy equivalence. Its inverse inserts the zero extra coordinate. -/
def retract (h : Homotopy (𝟙 Y) 0) : HomotopyEquiv Z X where
  hom := c.bicone.fst
  inv := c.bicone.inl
  homotopyInvHomId := Homotopy.ofEq c.bicone.inl_fst
  homotopyHomInvId := by
    have ht := (Homotopy.ofEq (rfl : c.bicone.fst ≫ c.bicone.inl =
      c.bicone.fst ≫ c.bicone.inl)).add
        ((h.compLeft c.bicone.snd).compRight c.bicone.inr)
    rw [Category.comp_id, comp_zero, zero_comp, add_zero, c.total] at ht
    exact ht.symm

end SHIGURE.Ariadne.Subdivision.Split.Coordinates
