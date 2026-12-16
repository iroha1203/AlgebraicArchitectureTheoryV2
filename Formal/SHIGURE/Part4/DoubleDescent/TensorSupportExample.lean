import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportWritten
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclExample

/-! # Two opposite inclusion requirements with the same tensor equation -/

noncomputable section
namespace SHIGURE.TensorSupport.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent RealizationFamilies
  DeclarationContext DeclarationContext.Selected TensorRealization TensorDomains TensorMono.Example
open TensorDecl.Example (presentation unit)
open DomainLaws (At arrow Holds holds_iff_factor)
open scoped ZeroObject

/-- Refer to the relation and the partial constant together. -/
def names : Set (Declaration presentation) := {.relation (), .partialOp ()}

/-- The selected signature also contains the output sort of the partial operation. -/
abbrev sig := signature (closure names)

/-- The required relation and partial operation are present. -/
theorem both : Declaration.relation () ∈ (closure names).declarations ∧
    Declaration.partialOp () ∈ (closure names).declarations :=
  ⟨subset_closure _ (by simp [names]), subset_closure _ (by simp [names])⟩

/-- A single original carrier and no total symbols. -/
def base : QuasiCoherentSchemeTensorStructure (Spec (CommRingCat.of ℤ)) sig :=
  ⟨⟨fun _ => line, (fun t => nomatch t.val), (fun q => nomatch q.val)⟩, fun _ => unit.property⟩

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
def relation : At sig [] := ⟨.inl ⟨(), both.1⟩, rfl⟩

/-- The specified domain of the partial constant. -/
def partialDomain : At sig [] := ⟨.inr ⟨(), both.2⟩, rfl⟩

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

/-- The actual symbol giving the linear value on the partial domain. -/
abbrev operation : (expanded sig).Total := Sum.inr (Sum.inr (Sum.inr ⟨(), both.2⟩))

/-- The written tensor Law sets the partial value on its domain to zero. -/
def vanish : TensorLaw ℤ (expanded sig) where
  source := .arguments ((expanded sig).totalArity operation).inputs
  target := .sort ((expanded sig).totalArity operation).output
  left := .total operation
  right := .zero _ _

/-- Use a nonempty equation family on the expanded signature. -/
def equations : AffineLawPresentation ℤ (expanded sig) where
  tensorIndex := Unit
  tensorLaw _ := vanish
  polynomialIndex := Empty
  inputs := Empty.elim
  output := Empty.elim
  polynomialLaw i := nomatch i

/-- The unary operation on the zero domain really is zero. -/
theorem operation_zero : model.obj.obj.total operation = 0 := by
  change (tensorModuleRightUnit (source (.inr ⟨(), both.2⟩))).hom ≫ (0 : source (.inr ⟨(), both.2⟩) ⟶ line) = 0
  exact comp_zero

/-- The equation holds in the original scheme semantics on every affine open. -/
theorem equation_holds : TensorLaws.laws equations (𝟙 _) model.obj := by
  intro U
  constructor
  · intro i
    change PiTensorProduct.lift ((sectionsStructure model.obj.obj U.1).total operation) = 0
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.lift ((sectionsStructure model.obj.obj U.1).total operation)
      (PiTensorProduct.tprod _ x) = 0
    rw [PiTensorProduct.lift.tprod]
    change (model.obj.obj.total operation).val.app (op U.1)
      (pureTensorSections model.obj.obj.carrier U.1
        ((expanded sig).totalArity operation).inputs x) = 0
    rw [operation_zero]
    rfl
  · intro i
    exact nomatch i

/-- Reverse only the inclusion, keeping exactly the same written equation. -/
def written (forward : Bool) : Written ℤ presentation where
  refs := names
  equations := equations
  index := Unit
  clauses _ := if forward then ⟨[], partialDomain, relation⟩ else ⟨[], relation, partialDomain⟩

/-- The supported test distinguishes the two directions on the very same model. -/
theorem supported_contrast :
    (condition (𝟙 _) (written true)).test (TensorBridge.decompose (U := closure names) model) ∧
    ¬ (condition (𝟙 _) (written false)).test (TensorBridge.decompose (U := closure names) model) :=
  ⟨(test_whole _ (written true) model).mpr ⟨equation_holds, fun _ => contrast.1⟩,
    fun h => contrast.2 (((test_whole _ (written false) model).mp h).2 ())⟩

end SHIGURE.TensorSupport.Example
