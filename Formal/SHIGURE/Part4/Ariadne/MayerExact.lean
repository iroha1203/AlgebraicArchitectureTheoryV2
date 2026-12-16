import Formal.SHIGURE.Part4.Ariadne.MayerDegrees

/-! # The short exact sequence of complexes in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Mayer
open CategoryTheory Quiver Limits LocalKernel
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- Above degree three the two individual pieces are trivial, hence so is the biproduct. -/
theorem short_tail (n : ℕ) : (atDegree P U W H (n + 4)).ShortExact := by
  letI : Subsingleton ((atDegree P U W H (n + 4)).X₁) := inferInstanceAs (Subsingleton PUnit)
  letI : Subsingleton ((atDegree P U W H (n + 4)).X₃) := inferInstanceAs (Subsingleton PUnit)
  letI : Subsingleton ((complex P U H).X (n + 4)) := inferInstanceAs (Subsingleton PUnit)
  letI : Subsingleton ((complex P W H).X (n + 4)) := inferInstanceAs (Subsingleton PUnit)
  letI : Subsingleton ((atDegree P U W H (n + 4)).X₂) :=
    (coordinates (complex P U H) (complex P W H) (n + 4)).injective.subsingleton
  exact short_trivial _

/-- The first half of (11.6), as a short exact sequence of native cochain complexes. -/
theorem short_exact (c : Closed.Covers (pieces U W)) :
    (sequence P U W H).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  match n with
  | 0 => exact short0 P U W H c
  | 1 => exact short1 P U W H c
  | 2 => exact short2 P U W H c
  | 3 => exact short3 P U W H c
  | n + 4 => exact short_tail P U W H n

end SHIGURE.Ariadne.Mayer
