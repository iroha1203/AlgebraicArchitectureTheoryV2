import Formal.SHIGURE.Part4.Ariadne.RecodeReindex
import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.VisibleData

/-! # Recording the same kernel element in different bases in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module Visible
variable (C : Chart k L H) {I I' : Type*} (b : Basis I k (Hidden C)) (c : Basis I' k (Hidden C))

/-- Keep the public value and expand the private coefficients in the chosen basis. -/
def expand : (Values C × (I →₀ k)) ≃ C.Obj where
  toFun t := ⟨(t.1, b.repr.symm t.2)⟩
  invFun p := (p.point.1, b.repr p.point.2)
  left_inv t := Prod.ext rfl (b.repr.apply_symm_apply t.2)
  right_inv p := Fiber.Object.ext (Prod.ext rfl (b.repr.symm_apply_apply p.point.2))

/-- Coordinates of the same local repair in the chosen kernel basis. -/
def inBasis : Coding (LocalRepair H L.P C.U) (InducedCategory C.Obj (expand C b)) :=
  chain (localChart C) (reindex (expand C b))

/-- The change of basis preserves the whole object and each arrow after expansion. -/
theorem expand_change :
    changeTo (inBasis C b) (inBasis C c) ⋙ inducedFunctor (expand C c) =
      inducedFunctor (expand C b) :=
  reindex_change (localChart C) (expand C b) (expand C c)

/-- The public value is fixed and the kernel coefficients transform by
the usual change of basis. -/
theorem coefficients (z : Values C) (x : I →₀ k) :
    (changeTo (inBasis C b) (inBasis C c)).obj (z, x) =
      (z, c.repr (b.repr.symm x)) := by
  have eq := CategoryTheory.Functor.congr_obj (expand_change C b c) (z, x)
  exact (expand C c).eq_symm_apply.mpr eq

end SHIGURE.Ariadne.Recode
