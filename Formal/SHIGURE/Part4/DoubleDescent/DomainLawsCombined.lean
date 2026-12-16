import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsFamily

/-! # A written equation and opposite domain comparisons on the same model -/

noncomputable section
namespace SHIGURE.DomainLaws.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open RealizationFamilies TensorRealization TensorDomains TensorDomains.Example TensorMono.Example
universe v

/-- The actual symbol giving the linear value on the partial domain. -/
abbrev operation : (expanded sig).Total := Sum.inr (Sum.inr (Sum.inr ()))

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
  change (tensorModuleRightUnit (source (.inr ()))).hom ≫ (0 : source (.inr ()) ⟶ line) = 0
  exact comp_zero

/-- The equation holds in the original scheme semantics on every affine open. -/
theorem satisfies : TensorLaws.laws equations (𝟙 _) model.obj := by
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

/-- Keep the equation fixed and reverse only the inclusion. -/
theorem family_contrast :
    laws equations (fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) model ∧
    ¬ laws equations (fun _ : Unit => ⟨[], relation, partialDomain⟩) (𝟙 _) model :=
  ⟨⟨satisfies, fun _ => contrast.1⟩, fun h => contrast.2 (h.2 ())⟩

/-- The distinction persists with both kinds of Law at once on any cover. -/
theorem local_contrast (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    let D := (DomainCover.comparison sig U).obj model
    localLaws equations (fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) U D ∧
    ¬ localLaws equations (fun _ : Unit => ⟨[], relation, partialDomain⟩) (𝟙 _) U D :=
  ⟨(laws_iff _ _ _ U _).mp family_contrast.1,
    fun h => family_contrast.2 ((laws_iff _ _ _ U _).mpr h)⟩

/-- Gluing back the displayed pairwise datum recovers precisely the
original direction of inclusion while retaining the equation. -/
theorem recovered_contrast (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    let A := DomainCover.global U ((DomainCover.comparison sig U).obj model)
    laws equations (fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) A ∧
    ¬ laws equations (fun _ : Unit => ⟨[], relation, partialDomain⟩) (𝟙 _) A :=
  ⟨(global_iff _ _ _ U _).mpr (local_contrast U).1,
    fun h => (local_contrast U).2 ((global_iff _ _ _ U _).mp h)⟩

end SHIGURE.DomainLaws.Example
