import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeNames
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeDiagram
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverValid

/-! # Testing the two auxiliary maps after declaration restriction in Definition 10.4

## Implementation notes

The input comparison may change the tensor product by an isomorphism.
Test the actual expanded symbols so that precomposition by this comparison
preserves and reflects both properties. No coefficient flatness is needed here.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v w t a b c d
variable {σ τ : Signature.{u}} (n : SignatureNames σ τ)

open DomainCover

/-- Restriction of a primitive map identifies its monicity and invertibility
tests with the original tests on the selected symbol. -/
private theorem operation_tests {I J : Type u} {S : Scheme.{u}} (f : I → J)
    (E : J → S.Modules) {i : Arity I} {j : Arity J}
    (h : ⟨i.inputs.map f, f i.output⟩ = j)
    (q : tensorModules E j.inputs ⟶ E j.output) :
    (Mono (schemeOperationRestriction f E h q) ↔ Mono q) ∧
      (IsIso (schemeOperationRestriction f E h q) ↔ IsIso q) := by
  subst j
  change (Mono ((tensorModulesReindexIso f E i.inputs).hom ≫ q) ↔ Mono q) ∧
    (IsIso ((tensorModulesReindexIso f E i.inputs).hom ≫ q) ↔ IsIso q)
  rw [isIso_iff_mono_and_epi, mono_comp_iff_of_isIso, epi_comp_iff_of_epi,
    ← isIso_iff_mono_and_epi]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The restriction of Definition 10.4 retaining all the chosen auxiliary sorts. -/
abbrev retain (S : Scheme.{u}) : Presentation S τ ⥤ Presentation S σ :=
  (diagramCut (expandedNames n)).cut S

/-- The two tests are precisely those on the slots whose names are selected. -/
theorem valid_retain_iff {S : Scheme.{u}} (A : Presentation S τ) :
    valid σ S ((retain n S).obj A) ↔ ∀ d : Slot σ,
      IsIso (A.obj.total (identify τ (slotMap n d))) ∧
        Mono (A.obj.total (includeDomain τ (slotMap n d))) := by
  rw [valid_iff]
  apply forall_congr'
  intro d
  let e := expandedNames n
  exact and_congr
    (operation_tests e.onSort A.obj.carrier (e.totalArity (identify σ d))
      (A.obj.total (e.onTotal (identify σ d)))).2
    (operation_tests e.onSort A.obj.carrier (e.totalArity (includeDomain σ d))
      (A.obj.total (e.onTotal (includeDomain σ d)))).1

/-- Valid partial tensor presentations restrict along all declaration names. -/
theorem valid_retain {S : Scheme.{u}} (A : Presentation S τ) (h : valid τ S A) :
    valid σ S ((retain n S).obj A) :=
  (valid_retain_iff n A).mpr fun d => (valid_iff A).mp h (slotMap n d)

end SHIGURE.TensorDomains
