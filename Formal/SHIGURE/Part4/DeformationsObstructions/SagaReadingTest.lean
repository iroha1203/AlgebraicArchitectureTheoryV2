import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingTestData

/-! # A natural extension can fail to respect repair relations -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Test
variable (A : Cᵒᵖ)

/-- Compare actual readings against the generated ideal, including the odd case. -/
theorem even_iff (n : ℤ) :
    (label C).extend A (FreeAbelianGroup.of n) = 0 ↔ (2 : ℤ) ∣ n := by
  rw [Reading.extend_of,Reading.chi,Equations.residual_zero]
  change n ∈ (parity C).ideal A ↔ _
  rw [ideal,Ideal.mem_span_singleton]

/-- A word killed by both constructions. -/
theorem same_zero : (collapse C).project A (FreeAbelianGroup.of (2 : ℤ)) = 0 ∧
    (label C).extend A (FreeAbelianGroup.of (2 : ℤ)) = 0 :=
  ⟨((collapse C).project_zero A _).mpr (AddSubgroup.mem_top _),
    (even_iff A 2).mpr (dvd_refl _)⟩

/-- Without the action hypotheses, a semantic relation may survive in the quotient ring. -/
theorem different : (collapse C).project A (FreeAbelianGroup.of (1 : ℤ)) = 0 ∧
    (label C).extend A (FreeAbelianGroup.of (1 : ℤ)) ≠ 0 :=
  ⟨((collapse C).project_zero A _).mpr (AddSubgroup.mem_top _),
    mt (even_iff A 1).mp (by decide)⟩

/-- Keep exactly the total integer label, independently of any equations. -/
private def summed (C : Type u) [Category.{v} C] : Presentation.{u,v,0} C where
  S := (Functor.const Cᵒᵖ).obj ℤ
  rel _ := (FreeAbelianGroup.lift (id : ℤ → ℤ)).ker
  stable _ := by
    intro x hx
    change FreeAbelianGroup.map (id : ℤ → ℤ) x ∈
      (FreeAbelianGroup.lift (id : ℤ → ℤ)).ker
    rw [FreeAbelianGroup.map_id]
    exact hx

/-- Quotient and restriction kill the zero-labelled generator but preserve
a nonzero generator, for every restriction in the diagram. -/
theorem survives {B : Cᵒᵖ} (f : A ⟶ B) :
    (summed C).cut f ((summed C).project A (FreeAbelianGroup.of (0 : ℤ))) = 0 ∧
    (summed C).cut f ((summed C).project A (FreeAbelianGroup.of (1 : ℤ))) ≠ 0 := by
  have test (n : ℤ) :
      (summed C).cut f ((summed C).project A (FreeAbelianGroup.of n)) = 0 ↔ n = 0 := by
    rw [Presentation.cut_project,Presentation.project_zero]
    change FreeAbelianGroup.lift (id : ℤ → ℤ)
      (FreeAbelianGroup.map id (FreeAbelianGroup.of n)) = 0 ↔ _
    rw [FreeAbelianGroup.map_id,AddMonoidHom.id_apply,FreeAbelianGroup.lift_apply_of]
    rfl
  exact ⟨(test 0).mpr rfl,mt (test 1).mp one_ne_zero⟩

end Test

end SHIGURE.Saga
