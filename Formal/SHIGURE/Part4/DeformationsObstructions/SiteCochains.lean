import Formal.SHIGURE.Part4.DeformationsObstructions.SiteDelete
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Cochains on all ordered fiber products of Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- The sections on the product belonging to every tuple. -/
abbrev Cochains (n : ℕ) := ∀ s : Fin (n+1) → I, M.obj (op (N.obj s).left)

/-- Restrict a section from an omitted tuple to the full product. -/
def component (s : Fin (n+2) → I) (i : Fin (n+2)) :
    Cochains N M n →+ M.obj (op (N.obj s).left) :=
  (M.map (N.omitAt s i).left.op).hom.comp (Pi.evalAddMonoidHom _ (face s i))

/-- The alternating sum uses each position, including repeated cover members. -/
def delta (n : ℕ) : Cochains N M n →+ Cochains N M (n+1) where
  toFun x s := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • component N M s i x
  map_zero' := by ext s; simp
  map_add' x y := by ext s; simp [smul_add,Finset.sum_add_distrib]

/-- The entries of the differential. -/
theorem delta_apply (x : Cochains N M n) (s : Fin (n+2) → I) :
    delta N M n x s = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • component N M s i x := rfl

end SHIGURE.SiteCech
