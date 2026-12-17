import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.Additive

/-! # Comparing nonnegative complexes across universe levels in Construction 11.20

## Implementation notes

Keep arbitrary source and target universes when specifying the action
on elements. For an ordinary morphism in mathlib use the given complexes
directly at a common level, or apply the canonical universe lift to both
complexes. This avoids a size condition on the kernels of the two towers.
-/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory
universe u v
variable {C : CochainComplex Ab.{u} ℕ} {D : CochainComplex Ab.{v} ℕ}

/-- A degreewise comparison, with its equation on successive terms. -/
structure Comparison (C : CochainComplex Ab.{u} ℕ) (D : CochainComplex Ab.{v} ℕ) where
  /-- The underlying homomorphism in each degree. -/
  app : ∀ n : ℕ, C.X n →+ D.X n
  /-- The elementary square at each differential. -/
  square : ∀ n (a : C.X n), D.d n (n + 1) (app n a) = app (n + 1) (C.d n (n + 1) a)

/-- At a common universe the comparison is an ordinary morphism. -/
def Comparison.native {B : CochainComplex Ab.{u} ℕ} (F : Comparison C B) : C ⟶ B where
  f n := AddCommGrpCat.ofHom (F.app n)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (F.square n))

/-- Apply the canonical universe lift in each degree. -/
abbrev enlarge (C : CochainComplex Ab.{u} ℕ) : CochainComplex Ab.{max u v} ℕ :=
  (AddCommGrpCat.uliftFunctor.{v,u}.mapHomologicalComplex (ComplexShape.up ℕ)).obj C

/-- The same comparison as a native morphism after changing universes. -/
def Comparison.raised (F : Comparison C D) : enlarge.{u,v} C ⟶ enlarge.{v,u} D where
  f n := AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp ((F.app n).comp AddEquiv.ulift.toAddMonoidHom))
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun a => congrArg ULift.up (F.square n a.down))

/-- Reading the lifted map recovers the comparison at every element. -/
theorem Comparison.raised_apply (F : Comparison C D) (n : ℕ) (x : C.X n) :
    (F.raised.f n (ULift.up x)).down = F.app n x := rfl

end SHIGURE.Ariadne.TowerMap
