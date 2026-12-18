import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # Naturality of the actual extension class used in Proposition 13.7

## Implementation notes

Use the two distinguished triangles of the actual short exact
sequences. Full faithfulness forces the third component in degree
zero, so no choice of cone comparison can change the sign.
-/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- A map of short exact sequences transports the extension class.
The third component completing the square is forced by the epimorphism
in the original abelian category and full faithfulness in degree zero. -/
theorem natural (f : S ⟶ T) :
    hS.extClass.comp (Ext.mk₀ f.τ₁) (add_zero 1) =
      (Ext.mk₀ f.τ₃).comp hT.extClass (zero_add 1) := by
  letI := HasDerivedCategory.standard C
  let F := singleFunctor C 0
  obtain ⟨c,h,k⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hT.singleTriangle_distinguished
    (F.map f.τ₁) (F.map f.τ₂) (by
      change F.map S.f ≫ F.map f.τ₂ = F.map f.τ₁ ≫ F.map T.f
      rw [← F.map_comp,← F.map_comp,f.comm₁₂])
  change F.map S.g ≫ c = F.map f.τ₂ ≫ F.map T.g at h
  haveI := hS.epi_g
  have eq : c = F.map f.τ₃ := by
    rw [← F.map_preimage c]
    apply congrArg F.map
    apply (cancel_epi S.g).mp
    apply F.map_injective
    rw [F.map_comp,F.map_comp,F.map_preimage,h,← F.map_comp,← F.map_comp,f.comm₂₃]
  rw [eq] at k
  ext
  simp only [Ext.comp_hom,Ext.mk₀_hom,ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.comp_mk₀,ShiftedHom.mk₀_comp]
  exact k

end ExtComparison

end SHIGURE.Dyadic
