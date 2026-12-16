import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample

/-! # A true inclusion and its false converse on the same operations -/

noncomputable section
namespace SHIGURE.DomainLaws.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
open TensorDomains TensorDomains.Example TensorMono.Example
open scoped ZeroObject

/-- The relation is the full unit and the partial constant has zero domain. -/
def source : Slot sig → (Spec (CommRingCat.of ℤ)).Modules
  | .inl _ => line
  | .inr _ => 0

/-- Both submodules are quasi-coherent. -/
theorem coherent (d : Slot sig) : IsQuasiCoherentModule (source d) := by
  cases d with
  | inl => exact unitModule_isQuasiCoherent _
  | inr =>
    exact IsQuasiCoherentModule.ofIso (isZero_cokernel_of_epi (𝟙 line)).isoZero
      (IsQuasiCoherentModule.cokernel (𝟙 line)
        (unitModule_isQuasiCoherent _) (unitModule_isQuasiCoherent _))

/-- Both maps go to the empty tensor, the structure sheaf itself. -/
def inc : ∀ d, source d ⟶ tensorModules base.obj.carrier (inputs sig d)
  | .inl _ => 𝟙 line
  | .inr _ => 0

/-- Use the unique map from the zero domain as the partial operation. -/
def model : TensorDomains.Model (Spec (CommRingCat.of ℤ)) sig :=
  ofDomains base source coherent inc (fun _ => 0) (fun d => by
    cases d with
    | inl => exact mono_contrast.1
    | inr => exact inferInstanceAs (Mono (0 : (0 : (Spec (CommRingCat.of ℤ)).Modules) ⟶ line)))

/-- The specified nullary relation. -/
def relation : At sig [] := ⟨.inl (), rfl⟩

/-- The specified domain of the partial constant. -/
def partialDomain : At sig [] := ⟨.inr (), rfl⟩

/-- The two designated submodules have a strict order. -/
theorem contrast :
    Holds model ⟨[], partialDomain, relation⟩ ∧
    ¬ Holds model ⟨[], relation, partialDomain⟩ := by
  have ea : arrow model relation = 𝟙 line := by
    simp only [arrow, relation, eqToHom_refl, Category.comp_id]
    exact ofDomains_inclusion base source coherent inc _ _ _
  have eb : arrow model partialDomain = (0 : (0 : (Spec (CommRingCat.of ℤ)).Modules) ⟶ line) := by
    simp only [arrow, partialDomain, eqToHom_refl, Category.comp_id]
    exact ofDomains_inclusion base source coherent inc _ _ _
  rw [holds_iff_factor, holds_iff_factor]
  change (∃ g, g ≫ arrow model relation = arrow model partialDomain) ∧
    ¬ ∃ g, g ≫ arrow model partialDomain = arrow model relation
  rw [ea, eb]
  exact ⟨⟨0, zero_comp⟩, fun ⟨_, h⟩ => nonzero (h.symm.trans comp_zero)⟩

end SHIGURE.DomainLaws.Example
