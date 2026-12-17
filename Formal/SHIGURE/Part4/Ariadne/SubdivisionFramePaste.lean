import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameMove
import Formal.SHIGURE.Part4.Ariadne.PastingScript

/-! # Preserving actual three-cell comparisons in Theorem 11.12 -/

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

/-- The entire automorphism of a substituted script is unchanged,
with the last factor still applied last. -/
theorem paste_eq {a b : Path x y} (l : Script K.toFaces a b) :
    (F.frame H).paste ((insert e).script K (extra e) l) = H.paste l := by
  induction l with
  | nil => rfl
  | cons l s ih =>
    change Step K.toFaces _ _ at s
    exact congrArg₂ (· * ·) (F.move_eq H s) ih

/-- No extra three-cell test is imposed or lost. In particular
coherence need not be assumed in either direction. -/
theorem coherent_iff : (F.frame H).Coherent ↔ H.Coherent := by
  change (∀ g : K.G, (F.frame H).paste ((insert e).script K (extra e) (K.upper g)) =
    (F.frame H).paste ((insert e).script K (extra e) (K.lower g))) ↔ _
  simp only [F.paste_eq]
  rfl

end Factor

end SHIGURE.Ariadne.Subdivision
