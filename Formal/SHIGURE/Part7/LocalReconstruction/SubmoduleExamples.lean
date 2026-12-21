import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleChange
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatExample
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Defined arguments and scalar changes of a domain

## Implementation notes

Test the first projection on the submodule with zero second component.
The same proposed output can be accepted, rejected on a defined input,
or rejected together with every other output on an undefined input.
The coefficient tests use the actual reduction modulo two of Part 4.
-/

namespace SHIGURE.Reconstruction.DomainExamples

open scoped TensorProduct

noncomputable section

/-- The first direct summand as a submodule of the two-generator module. -/
def axis : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)

/-- Evaluation is restricted to the specified submodule. -/
def projection : PartialTables ℤ (ℤ × ℤ) ℤ :=
  PartialTables.read axis ((LinearMap.fst ℤ ℤ ℤ).comp axis.subtype)

/-- The admitted input and its unique observed output. -/
theorem accepts : projection.domain.inclusion.value ((1, 0), (1, 0)) ∧
    projection.graph.value ((1, 0), 1) := by
  have h : ((1, 0) : ℤ × ℤ) ∈ axis := rfl
  exact ⟨⟨h, rfl⟩, h, rfl⟩

/-- The domain and graph reject different kinds of input. -/
theorem rejects : ¬ projection.graph.value ((1, 0), 0) ∧
    ¬ projection.domain.member.value (1, 1) ∧
    ∀ y : ℤ, ¬ projection.graph.value ((1, 1), y) := by
  have h : ¬ projection.domain.member.value (1, 1) := (show (1 : ℤ) ≠ 0 from one_ne_zero)
  exact ⟨fun hy => one_ne_zero (projection.unique accepts.2 hy), h,
    fun y hy => h ((projection.defined _).mpr ⟨y, hy⟩)⟩

/-- Retraction of the axis inclusion. -/
def retract : (ℤ × ℤ) →ₗ[ℤ] axis :=
  ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict axis fun _ => rfl

/-- A split inclusion survives even this nonflat reduction. -/
theorem split_survives :
    Function.Injective (projection.domain.native.subtype.baseChange (ZMod 2)) := by
  have h : retract.comp axis.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext rfl (show x.val.2 = 0 from x.property).symm)
  exact (LocalFlat.split (ZMod 2) axis.subtype retract h).2

/-- The even subgroup with all its original inclusion tests. -/
def doubles : DomainTables ℤ ℤ :=
  DomainTables.read (LinearMap.range ((2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))

/-- The inverse of this equivalence is a partial linear operation on the integers. -/
def doubleEquiv : ℤ ≃ₗ[ℤ] doubles.native :=
  LinearEquiv.ofInjective ((2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) LocalFlat.Example.twice.1

/-- The graph of halving is specified only on the even integers. -/
def halves : PartialTables ℤ ℤ ℤ :=
  PartialTables.read doubles.native doubleEquiv.symm.toLinearMap

/-- The original table accepts every even input with its half. -/
theorem halves_test (x : ℤ) : halves.graph.value (2 * x, x) := by
  rw [two_mul, ← two_smul ℕ x]
  exact ⟨(doubleEquiv x).property, doubleEquiv.symm_apply_apply x⟩

/-- The same coefficient change destroys the inclusion for this domain. -/
theorem lost :
    ¬ Function.Injective (doubles.native.subtype.baseChange (ZMod 2)) := by
  let f := (2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  let e := doubleEquiv
  have h : f = doubles.native.subtype.comp e.toLinearMap := rfl
  intro hinj
  apply LocalFlat.Example.twice.2
  change Function.Injective (f.baseChange (ZMod 2))
  rw [h, LinearMap.baseChange_comp]
  exact hinj.comp (e.baseChange ℤ (ZMod 2) _ _).injective

/-- Taking the image alone cannot fix this failure. There is no value
map on the image compatible with extension of the original halving map. -/
theorem no_halves_on_image :
    let i := doubles.native.subtype.baseChange (ZMod 2)
    ¬ ∃ v : LinearMap.range i →ₗ[ZMod 2] ZMod 2 ⊗[ℤ] ℤ,
      ∀ z, v ⟨i z, ⟨z, rfl⟩⟩ = doubleEquiv.symm.toLinearMap.baseChange (ZMod 2) z := by
  intro i
  rintro ⟨v, hv⟩
  apply lost
  intro x y h
  apply (doubleEquiv.symm.baseChange ℤ (ZMod 2) _ _).injective
  change doubleEquiv.symm.toLinearMap.baseChange (ZMod 2) x =
    doubleEquiv.symm.toLinearMap.baseChange (ZMod 2) y
  rw [← hv, ← hv]
  exact congrArg v (Subtype.ext h)

/-- Both coefficient predicates hold on the first summand and fail for
the even subgroup, at the same nonflat coefficient map. -/
theorem extension_tests :
    projection.domain.Split ∧ ¬ doubles.Split ∧
      projection.domain.Admits (ZMod 2) ∧ ¬ doubles.Admits (ZMod 2) := by
  refine ⟨⟨retract, ?_⟩, ?_, split_survives, lost⟩
  · apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext rfl (show x.val.2 = 0 from x.property).symm)
  · rintro ⟨p, hp⟩
    exact lost (LocalFlat.split (ZMod 2) doubles.native.subtype p hp).2

end

end SHIGURE.Reconstruction.DomainExamples
