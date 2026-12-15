import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftFiber
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A rank-one basis change invisible after reduction (Setting 12.1)

The linear realization with one carrier and no operations has arbitrary
linear isomorphisms as its comparisons. On the free line over the integers
modulo four, negation is distinct from the identity but reduces to it.
-/

noncomputable section
namespace SHIGURE.Unmarked
open CategoryTheory SquareZero

/-- The actual extension of modules along the square-zero reduction. -/
abbrev scalar := ModuleCat.extendScalars.{0,0,0} modTwo.toRingHom

/-- The one-dimensional free carrier with all changes of basis retained. -/
abbrev line : Core (ModuleCat.{0} (ZMod 4)) := ⟨ModuleCat.of (ZMod 4) (ZMod 4)⟩

/-- Negation on the lifted line, including its inverse. -/
def sign : line ⟶ line :=
  ⟨⟨-𝟙 _, -𝟙 _, by simp, by simp⟩⟩

/-- The two linear maps differ on the lifted unit. -/
theorem sign_ne : sign ≠ 𝟙 line := by
  intro h
  have e := congrArg (fun f : line ⟶ line => f.iso.hom (1 : ZMod 4)) h
  exact (by decide : (-1 : ZMod 4) ≠ 1) e

/-- On the reduction, negation acts as the identity on the entire module. -/
theorem sign_reduce : scalar.core.map sign = 𝟙 _ := by
  apply Core.hom_ext
  change scalar.map (-𝟙 line.of) = 𝟙 _
  have h (x : scalar.obj line.of) : -x = x := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  letI := modTwo.toRingHom.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rw [ModuleCat.ExtendScalars.map_tmul, show (-𝟙 line.of) x = -x from rfl,
    TensorProduct.tmul_neg, ModuleCat.id_apply]
  exact h _

/-- The groupoid sees a comparison absent from the discrete lifts. -/
theorem line_not_full : ¬ (forget scalar.core (scalar.core.obj line)).Full :=
  not_full _ _ ⟨line, rfl⟩ sign sign_reduce sign_ne

end SHIGURE.Unmarked
