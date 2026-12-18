import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCoordinates

/-! # Recovery after extension by zero in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory

/-- The same comparison on sections works at all integer degrees. -/
theorem regrade_recovers (C : CochainComplex Ab.{u} ℕ)
    (D : ℕ → CochainComplex Ab.{u} ℕ) (r : ∀ n, D (n+1) ⟶ D n) (p : ∀ n, C ⟶ D n)
    (h : ∀ a, Recovers (C.X a) (fun n => (D n).X a)
      (fun n => (r n).f a) (fun n => (p n).f a)) (b : ℤ) :
    Recovers ((regrade.obj C).X b) (fun n => (regrade.obj (D n)).X b)
      (fun n => (regrade.map (r n)).f b) (fun n => (regrade.map (p n)).f b) := by
  by_cases m : ∃ a, (ComplexShape.embeddingUpIntGE 0).f a = b
  · obtain ⟨a,e⟩ := m
    exact transfer (coordinates C e) (fun n => coordinates (D n) e)
      (fun n => coordinates_apply (r n) e) (fun n => coordinates_apply (p n) e) (h a)
  · haveI := absent C b (not_exists.mp m)
    intro x _
    refine ⟨0,fun n => ?_,fun _ _ => Subsingleton.elim _ _⟩
    exact (absent (D n) b (not_exists.mp m)).elim _ _

end SHIGURE.Exhaustion
