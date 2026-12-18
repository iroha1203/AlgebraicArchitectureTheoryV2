import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSigned

/-! # The kernel of the signed sum (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- With the value at zero fixed to zero, the other two values are the first
two edge entries. Their differential restores the entire ordered cochain. -/
theorem restore (a : Array1) (h : delta nerve M 1 (table a) = 0) (z : total a = 0) :
    delta nerve M 0 (primitive a) = table a := by
  let b : Array1 := fun i j => a 0 j - a 0 i
  have t : delta nerve M 0 (primitive a) = table b := differences _
  have g : delta nerve M 1 (table b) = 0 := by rw [← t,SiteCech.square]
  have d := (alternating a h).1 0
  have e : b = a := by
    refine (recover b g).symm.trans (Eq.trans ?_ (recover a h))
    dsimp only [b]
    rw [d,sub_zero,sub_zero,last a z]
  exact t.trans (congrArg table e)

/-- The actual cycles with repeated indices. -/
abbrev Cycles := (delta nerve M 1).ker

/-- The signed sum on representatives. -/
def signed : Cycles →+ ZMod 2 :=
  total.comp (table.symm.toAddMonoidHom.comp (delta nerve M 1).ker.subtype)

/-- Precisely the image of the previous differential is killed. -/
theorem exact_iff (x : Cycles) :
    classOf nerve M 1 x = 0 ↔ signed x = 0 := by
  rw [classOf_zero nerve M (n := 0)]
  constructor
  · rintro ⟨y,h⟩
    change total (table.symm x.val) = 0
    rw [← h,kills]
  · intro h
    have e := table.apply_symm_apply x.val
    have g : delta nerve M 1 (table (table.symm x.val)) = 0 := by rw [e]; exact x.property
    exact ⟨_,(restore _ g h).trans e⟩

end Cohomology

end SHIGURE.Triangle
