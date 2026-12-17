import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleAction

/-! # Complete translation data with independent local choices -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace IntegerTest
open Cech Cech.Test

/-- The comparison total is computed by adding the original translations. -/
theorem read_total (A : Diagramᵒᵖ) :
    reading.extend A = (value A).toAddMonoidHom.comp total := by
  symm
  apply reading.unique
  intro n
  change value A (total (FreeAbelianGroup.of n)) = value A n
  rw [total, FreeAbelianGroup.lift_apply_of,id_eq]

/-- A nonzero integer survives whenever it is read. -/
theorem value_zero (A : Diagramᵒᵖ) (n : ℤ) : value A n = 0 ↔ n = 0 := by
  refine (Ideal.Quotient.eq_zero_iff_mem (I := observations.ideal A) (a := (show observations.O.obj A from n))).trans ?_
  rw [ideal]
  exact Submodule.mem_bot _

/-- All intersections contain the unique point of the underlying space. -/
theorem inhabited (A : Diagram) : () ∈ A.val := by
  obtain ⟨A,S,_,rfl⟩ := A
  exact Set.mem_iInter₂.mpr fun _ _ => trivial

/-- Choose semantic states zero and equation lifts zero and one. -/
def data : LocalData actions where
  state _ := (0 : ℤ)
  lift z := value _ ((z 0).val : ℤ)
  complete A _ := by
    intro g hg
    change reading.extend (op A) g = 0 at hg
    rw [read_total] at hg
    exact (value_zero _ _).mp hg
  covers A _ := by
    intro x
    obtain ⟨n,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨FreeAbelianGroup.of n,reading.extend_of _ n⟩
  emptySem A h := False.elim (Set.nonempty_iff_ne_empty.mp ⟨(),inhabited A⟩ h)
  emptyEq A h := False.elim (Set.nonempty_iff_ne_empty.mp ⟨(),inhabited A⟩ h)

end IntegerTest

end SHIGURE.Saga
