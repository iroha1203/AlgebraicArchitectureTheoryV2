import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePart

/-! # Fixed laws under subdivision in Theorem 11.12 -/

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

/-- Test a fixed law on the two substituted paths, with the same
comparison and precisely the same failure value as before. -/
theorem fixed_eq (f : K.F) :
    (F.frame H).delta (.inl f) = 0 ↔ H.delta f = 0 := by
  rw [F.delta_eq]

/-- The condition on any fixed piece is invariant under substitution.
This holds for every piece, including a piece containing the split edge. -/
theorem fixed_iff (U : Closed K) :
    (part e U).Fixed (F.frame H) ↔ U.Fixed H := by
  constructor
  · intro h f hf
    exact (H.delta_zero_iff f).mp ((F.fixed_eq H f).mp
      (((F.frame H).delta_zero_iff (.inl f)).mpr (h _ ⟨f,hf,rfl⟩)))
  · rintro h _ ⟨f,hf,rfl⟩
    exact ((F.frame H).delta_zero_iff (.inl f)).mp ((F.fixed_eq H f).mpr
      ((H.delta_zero_iff f).mpr (h f hf)))

end Factor

end SHIGURE.Ariadne.Subdivision
