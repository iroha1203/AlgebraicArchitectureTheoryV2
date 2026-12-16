import Formal.SHIGURE.Part4.Ariadne.RuleRecordGroupoid

/-! # Transport of primitive equivariance and face tests in Definition 8.1 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
namespace Comparison
variable {A B : Record H L S W} (f : Comparison A B)

include f in
/-- The operation square transports equivariance at every input. -/
theorem equivariant (a : (regular (R := R) A.op).Equivariant) :
    (regular (R := R) B.op).Equivariant := by
  intro e g y
  obtain ⟨b, rfl⟩ := (f.raw.bijective e.1).surjective y
  change B.op e (g + f.raw.app _ b) = R.edgeRho e g + B.op e (f.raw.app _ b)
  have h : A.op e (g + b) = R.edgeRho e g + A.op e b := a e g b
  rw [← f.raw.equivariant, ← f.raw.square, h, f.raw.equivariant, f.raw.square]

/-- Comparisons commute with path evaluation even on unsuccessful outputs. -/
theorem run_square (w : Path x y) (b : R.A x) :
    f.raw.app y (ActiveOps.run A.op w b) = ActiveOps.run B.op w (f.raw.app x b) := by
  induction w with
  | nil => rfl
  | @cons y z a e ih =>
    exact (f.raw.square ⟨y, z, e⟩ _).trans (congrArg (B.op ⟨y, z, e⟩) ih)

include f in
/-- The same external defect acts on both records, so the entire face Law transports. -/
theorem laws (a : (regular (R := R) A.op).Laws H) : (regular (R := R) B.op).Laws H := by
  intro k y
  obtain ⟨b, rfl⟩ := (f.raw.bijective (K.src k)).surjective y
  have h : H.delta k + ActiveOps.run A.op (K.left k) b = ActiveOps.run A.op (K.right k) b :=
    a k b
  change H.delta k + ActiveOps.run B.op (K.left k) (f.raw.app _ b) =
    ActiveOps.run B.op (K.right k) (f.raw.app _ b)
  rw [← f.run_square, ← f.raw.equivariant, h, f.run_square]

end Comparison
end ActionRule
end SHIGURE.Ariadne
