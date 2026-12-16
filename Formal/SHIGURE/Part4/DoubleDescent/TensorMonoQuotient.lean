import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullback

/-!
# The quotient test for submodule Laws in Setting 10.1

## Implementation notes

Write a domain as a monomorphism into its ambient module. This retains
a chosen source for a partial operation while the comparison with
mathlib subobjects removes any dependence of inclusion on this choice.
-/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {L M N : C}

/-- A map lands in a specified domain exactly when its composite
with the quotient vanishes. The factor, if present, is unique. -/
theorem factor_iff (i : L ⟶ M) (j : N ⟶ M) [Mono j] :
    (∃ d, d ≫ j = i) ↔ i ≫ cokernel.π j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [Category.assoc, cokernel.condition, comp_zero]
  · intro h
    let l := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel j)
    let d := KernelFork.IsLimit.lift' l i h
    exact ⟨d.val, d.property⟩

/-- Theorem 10.3 tests the ordinary mathlib subobject order by the
same quotient, without a chosen splitting. -/
theorem subobject_iff (i : L ⟶ M) (j : N ⟶ M) [Mono i] [Mono j] :
    Subobject.mk i ≤ Subobject.mk j ↔ i ≫ cokernel.π j = 0 := by
  rw [← factor_iff]
  exact ⟨fun h => ⟨_, Subobject.ofMkLEMk_comp h⟩,
    fun ⟨d, e⟩ => Subobject.mk_le_mk_of_comm d e⟩

end SHIGURE.TensorMono
