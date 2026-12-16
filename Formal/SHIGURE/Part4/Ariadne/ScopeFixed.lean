import Formal.SHIGURE.Part4.Ariadne.PieceComplex
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Fixed parts and the relative defect in Construction 11.2

## Implementation notes

The fixed condition is imposed on the original path comparisons
before introducing any cochain equation. A frame satisfying the
three-cell hypothesis already has consistent comparisons on every
retained three-cell. The relative groups use the actual mathlib
kernels of restriction, with no choice of coordinates off the piece.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

namespace Closed
variable (P : Closed K) (R : Selection p q X)

/-- Relative vertex cochains. -/
abbrev rel0 := (P.cut0 R).ker

/-- Relative edge cochains. -/
abbrev rel1 := (P.cut1 R).ker

/-- Relative face cochains. -/
abbrev rel2 := (P.cut2 R).ker

/-- Relative three-cell cochains. -/
abbrev rel3 := (P.cut3 R).ker

variable {R} (H : Frame K R)

/-- Every retained face law holds for the reference operations. -/
def Fixed : Prop := ∀ f ∈ P.faces,
  R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f)

/-- Exactly the fixed parts have zero restricted defect. -/
theorem fixed_iff : P.Fixed H ↔ P.delta H = 0 := by
  constructor
  · intro h
    exact funext fun f => (H.delta_zero_iff _).mpr (h f.val f.property)
  · intro e f hf
    exact (H.delta_zero_iff _).mp (congrFun e ⟨f, hf⟩)

/-- The actual defect gives a cochain in the relative group. -/
def defect (e : P.Fixed H) : P.rel2 R := ⟨H.delta, (P.fixed_iff H).mp e⟩

end Closed
end SHIGURE.Ariadne
