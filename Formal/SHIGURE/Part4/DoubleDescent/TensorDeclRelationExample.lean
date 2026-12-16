import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclFactor

/-! # Failing to preserve a tensor relation on the nullary input -/

noncomputable section
namespace SHIGURE.TensorDecl.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
  TensorMono.Example DeclFields
open scoped ZeroObject

/-- The relation on the tensor unit. -/
abbrev predicate : Declaration presentation := .relation ()

/-- Its profile uses the tensor unit independently of the carrier family. -/
abbrev carriers : Family (QC (Spec (CommRingCat.of ℤ))) (scope predicate) :=
  fun _ _ => unit

/-- The relation given by the entire module. -/
def top : (relation _ predicate []).Value carriers :=
  ⟨unit, 𝟙 line, mono_contrast.1, 0⟩

/-- The zero submodule is quasi-coherent as the cokernel of the identity. -/
def bottom : (relation _ predicate []).Value carriers :=
  ⟨⟨0, IsQuasiCoherentModule.ofIso (isZero_cokernel_of_epi (𝟙 line)).isoZero
    (IsQuasiCoherentModule.cokernel (𝟙 line) unit.property unit.property)⟩,
    0, inferInstance, 0⟩

/-- Preservation distinguishes the two inclusion directions even with no inputs. -/
theorem relation_contrast :
    (relation _ predicate []).Pres bottom top (fun _ _ => 𝟙 _) ∧
      ¬ (relation _ predicate []).Pres top bottom (fun _ _ => 𝟙 _) := by
  rw [relation_pres_iff, relation_pres_iff]
  refine ⟨⟨0, ?_⟩, fun ⟨k, h⟩ => ?_⟩
  · exact zero_comp.trans zero_comp.symm
  · change 𝟙 line ≫ 𝟙 line = k ≫ 0 at h
    exact nonzero (by simpa using h)

end SHIGURE.TensorDecl.Example
