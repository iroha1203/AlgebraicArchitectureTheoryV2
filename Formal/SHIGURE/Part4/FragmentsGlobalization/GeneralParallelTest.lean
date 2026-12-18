import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralGlobal
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Two solution transitions over the same declaration inclusion

## Implementation notes

Multiplicative zero equalizes the two parallel arrows. Keeping the
original diagram rules out the value one, although both labels have
the same interpretation on declarations in the recovery test.
-/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory Opposite
namespace Test

/-- The endomorphisms are the two elements of the multiplicative monoid mod two. -/
abbrev Index := SingleObj (ZMod 2)

/-- The zero endomorphism equalizes any parallel pair. -/
theorem filtered : IsFiltered Index where
  nonempty := ⟨SingleObj.star _⟩
  cocone_objs X Y := ⟨X,𝟙 X,(0 : ZMod 2),trivial⟩
  cocone_maps X Y f g := by
    refine ⟨Y,(0 : ZMod 2),?_⟩
    let a : ZMod 2 := f
    let b : ZMod 2 := g
    exact (zero_mul a).trans (zero_mul b).symm

/-- A finite set of possible solutions with two distinct transitions. -/
def alternatives : Indexᵒᵖ ⥤ Type where
  obj _ := ZMod 2
  map f := ↾(fun x : ZMod 2 => x * f.unop)
  map_id _ := by ext x; exact mul_one x
  map_comp f g := by ext x; exact (mul_assoc x f.unop g.unop).symm

/-- A common solution exists but the element one cannot be chosen. -/
theorem excluded :
    Nonempty alternatives.sections ∧
    ∀ x : alternatives.sections, x.val (op (SingleObj.star _)) ≠ (1 : ZMod 2) := by
  haveI := filtered
  haveI : ∀ i, Nonempty (alternatives.obj i) := fun _ => ⟨(0 : ZMod 2)⟩
  haveI : ∀ i, Finite (alternatives.obj i) := fun _ => inferInstanceAs (Finite (ZMod 2))
  refine ⟨(Solutions.compatible alternatives).to_subtype,fun x e => ?_⟩
  have h := x.property (SingleObj.toEnd (ZMod 2) 0).op
  let y : ZMod 2 := x.val (op (SingleObj.star _))
  change y * 0 = y at h
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) ((mul_zero y).symm.trans (h.trans e))

end Test

end SHIGURE.Fragments.General
