import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicOnto
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicRetraction

/-! # Vanishing of the extension class and the integer recurrence -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

open CountableTower

/-- Vanishing means that the evaluation extends across the first free map. -/
theorem factor (a : ℕ → ℤ) : classOf a = 0 ↔
    ∃ l : F ℤ →ₗ[ℤ] ℤ, l.comp (b ℤ) = Extension.evaluate a := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ short_exact (ModuleCat.of ℤ ℤ)
      (Ext.mk₀ (ModuleCat.ofHom (Extension.evaluate a))) (add_zero 1) h
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    rw [Ext.mk₀_comp_mk₀] at hu
    have hmap := (Ext.mk₀_bijective _ _).injective hu
    exact ⟨f.hom,congrArg ModuleCat.Hom.hom hmap⟩
  · rintro ⟨l,hl⟩
    let u : resolution.X₂ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom l
    have eq : resolution.f ≫ u = ModuleCat.ofHom (Extension.evaluate a) :=
      ModuleCat.hom_ext hl
    have t := short_exact.extClass_comp_assoc (Ext.mk₀ u) (h := add_zero 1)
    rw [Ext.mk₀_comp_mk₀,eq] at t
    exact t

/-- Exactness in the contravariant sequence detects precisely the
integer difference relation on representatives. -/
theorem zero_iff (a : ℕ → ℤ) :
    classOf a = 0 ↔ (Submodule.Quotient.mk a : LimOne (M := fun _ => ℤ) (doubling ℤ)) = 0 := by
  rw [factor,class_eq_zero_iff]
  simp only [doubling_apply]
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨fun n => l (e ℤ n),fun n => ?_⟩
    have t : l (b ℤ (e ℤ n)) = Extension.evaluate a (e ℤ n) :=
      LinearMap.congr_fun hl (e ℤ n)
    rw [relation,map_sub,map_smul,Extension.evaluate_e] at t
    exact t
  · rintro ⟨c,hc⟩
    let y : SemanticChanges.AffineProtocol.Solutions (fun _ => 0) a :=
      ⟨c,(SemanticChanges.AffineProtocol.zero_source_solution_iff a c).mpr hc⟩
    exact ⟨_,Extension.compatible_functional a y⟩

end ExtComparison

end SHIGURE.Dyadic
