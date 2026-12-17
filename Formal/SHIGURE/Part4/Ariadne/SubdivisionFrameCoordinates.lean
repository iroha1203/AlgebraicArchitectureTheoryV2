import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameTotal
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData

/-! # Identifying the last two cochain spaces in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e)

/-- No new face coordinate occurs. Retain the original value
at every face, including at all faces using the selected edge. -/
def faceEquiv (K : Cells V) : R.C2 K ≃+ F.selection.C2 (shape e K) where
  toFun := F.faces K
  invFun d f := d (.inl f)
  left_inv _ := rfl
  right_inv _ := by
    funext f
    rcases f with f | f
    · rfl
    · exact Empty.elim f
  map_add' _ _ := by
    funext f
    rcases f with f | f
    · rfl
    · exact Empty.elim f

/-- The three-cell coordinates already have the same names and targets. -/
def tripleEquiv (K : Cells V) : R.C3 K ≃+ F.selection.C3 (shape e K) :=
  AddEquiv.refl _

/-- The last square of the full cochain comparison commutes. -/
theorem face_square (c : R.C2 K) :
    F.selection.d2 (shape e K) (F.faceEquiv K c) = F.tripleEquiv K (R.d2 K c) :=
  F.d2_eq K c

/-- The original defect corresponds to the new one as an entire cochain. -/
theorem face_delta (H : Frame K R) : F.faceEquiv K H.delta = (F.frame H).delta := by
  funext f
  rcases f with f | f
  · exact (F.delta_eq H f).symm
  · exact Empty.elim f

end Factor

end SHIGURE.Ariadne.Subdivision
