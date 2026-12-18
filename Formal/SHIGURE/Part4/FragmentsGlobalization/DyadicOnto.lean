import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicClass

/-! # Every extension of the dyadic localization is represented by a sequence -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

/-- Projectivity of the middle term of the actual free resolution. -/
theorem projective : Projective resolution.X₂ := by
  haveI := free ℤ
  exact inferInstanceAs (Projective (ModuleCat.of ℤ (F ℤ)))

/-- The calculated extension classes exhaust the derived Ext group. -/
theorem surjective : Function.Surjective classOf := by
  intro q
  haveI := projective
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ short_exact (ModuleCat.of ℤ ℤ)
    q (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  let l : F ℤ →ₗ[ℤ] ℤ := f.hom
  refine ⟨(Finsupp.lift ℤ ℤ ℕ).symm l,?_⟩
  have eq : Extension.evaluate ((Finsupp.lift ℤ ℤ ℕ).symm l) = l :=
    (Finsupp.lift ℤ ℤ ℕ).apply_symm_apply _
  change short_exact.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (Extension.evaluate _)))
    (add_zero 1) = q
  rw [eq]
  exact hu

end ExtComparison

end SHIGURE.Dyadic
