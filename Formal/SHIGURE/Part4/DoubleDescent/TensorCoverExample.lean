import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverModels
import Formal.SHIGURE.Part2.Schemes.Effective.IndependentExamples

/-! # A specified zero element and a binary quantity on rational charts -/

noncomputable section
namespace SHIGURE.TensorCover.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeDescent SchemeDescent.EffectiveExamples RealizationFamilies

/-- A nullary operation and a quantity on two occurrences of the same sort. -/
def sig : Signature where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity _ := ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity _ := ⟨[(), ()], ()⟩

/-- Use the actual rank-one and rank-two chart modules of Part II. -/
def chart (i : Bool) : QuasiCoherentSchemeTensorStructure (rationalAffineCover.cover.X i) sig :=
  ⟨⟨fun _ => (independentChart i).obj, fun _ => 0, fun _ => 0⟩,
    fun _ => (independentChart i).property⟩

/-- The chartwise zero map preserves the specified element and quantity. -/
def collapse (i : Bool) : chart i ⟶ chart i :=
  ObjectProperty.homMk {
    onSort := fun _ => (independentZeroEnd.hom i).hom
    preservesTotal := fun _ => zero_comp.trans comp_zero.symm
    preservesQuantity := fun _ => zero_comp.trans comp_zero.symm }

/-- The chart endomorphisms are idempotent. -/
theorem idempotent (i : Bool) : collapse i ≫ collapse i = collapse i := by
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  let T := affineTildeFunctor (CommRingCat.of ℚ)
  let V := independentChartModule i
  exact congrArg (fun k => k.hom)
    ((T.map_comp (0 : V ⟶ V) (0 : V ⟶ V)).symm.trans (congrArg T.map zero_comp))

/-- These are genuine noninvertible tensor maps. If all were invertible
then the independent zero endomorphism of Part II would be the identity. -/
theorem contrast :
    (∀ i, IsIso (𝟙 (chart i))) ∧ ¬ ∀ i, IsIso (collapse i) := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  apply independentRationalDatum_distinguishes_maps
  apply CategoryTheory.Pseudofunctor.DescentData.hom_ext
  intro i
  have he : (𝟙 (chart i) : chart i ⟶ chart i) = collapse i := by
    letI := h i
    apply (cancel_mono (collapse i)).mp
    rw [Category.id_comp, idempotent]
  exact ObjectProperty.hom_ext _ (congrArg (fun k => k.hom.onSort ()) he)

end SHIGURE.TensorCover.Example
