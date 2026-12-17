import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData
import Formal.SHIGURE.Part4.Ariadne.PastingStep

/-! # Transport of oriented comparisons after subdivision in Theorem 11.12 -/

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
variable (F : Factor R e) (H : Frame K R)

/-- The original and subdivided suffixes have the same composite, so
uniqueness of strong transport identifies their vertical comparisons. -/
theorem suffix_eq (f : K.F) (b : Path (K.tgt f) y) :
    (F.frame H).suffix (.inl f) ((insert e).path b) = H.suffix f b := by
  have h := (F.frame H).suffix_spec (.inl f) ((insert e).path b)
  rw [F.path_eq] at h
  exact Strong.cancel_vertical (R.strong_path b) (h.trans (H.suffix_spec f b).symm)

/-- Identifying the path indices of a step preserves its actual comparison. -/
private theorem move_reindex {a b c d : Path x y} (h : a = c) (h' : b = d)
    (s : Step K.toFaces c d) :
    H.move (Substitute.reindex h h' s) = H.move s := by
  cases h
  cases h'
  rfl

/-- Both orientations of a substituted rewrite keep the original
comparison, including its transport through the entire suffix. -/
theorem move_eq {a b : Path x y} (s : Step K.toFaces a b) :
    (F.frame H).move ((insert e).step K (extra e) s) = H.move s := by
  cases s with
  | positive f _ b =>
    rw [Substitute.step_positive, move_reindex]
    exact F.suffix_eq H f b
  | negative f _ b =>
    rw [Substitute.step_negative, move_reindex]
    exact congrArg Inv.inv (F.suffix_eq H f b)

end Factor

end SHIGURE.Ariadne.Subdivision
