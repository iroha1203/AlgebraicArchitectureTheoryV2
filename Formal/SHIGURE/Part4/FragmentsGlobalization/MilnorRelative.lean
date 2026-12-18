import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRelative

/-! # Theorem 13.5 for the relative complex of Chapter 11 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open SHIGURE.Exhaustion CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) (P : Ariadne.Closed K) (H : Frame K R)

/-- For primary repairs the natural map is a quasi-isomorphism,
including the specified fixed cells of the original problem. -/
theorem relative_quasi :
    QuasiIso (toTotal (piece c P H) (transition c P H) (Exhaustion.project c P H)
      (project_transition c P H)) :=
  original_quasi _ _ _ _ (transition_onto c P H) (original_recovers c P H)

end SHIGURE.Milnor
