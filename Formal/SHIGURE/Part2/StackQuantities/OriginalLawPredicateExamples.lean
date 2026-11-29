import Formal.SHIGURE.Part2.StackQuantities.FixedSetOriginalModels

/-! # Actual original-Law predicate tests over the integers

Definition 6.9's original all-test predicate is tested on the fixed-set
presentation with the written Law `q(1) = 1`. The lawful map is the identity on
all integer labels; the unlawful map assigns zero to those same labels.

## Implementation notes

The original candidate equivalence builds actual sheaf maps from independent
integer-valued functions. The comparison theorem supplies all further tests,
coefficient algebras and operation-preserving common charts. In the converse
direction it uses the actual identity test and its full allowed-input chart.
Keeping this presentation, rather than replacing the Law by a scalar false
statement, makes failure occur at the original named input `1`.
-/

noncomputable section
namespace SHIGURE.StackQuantities.Examples

open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor SchemeDescent

/-- One actual nonempty state sort, with no pre-existing quantity values. -/
private def integerStateSignature : SHIGURE.Signature where
  SortType := PUnit
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity := PEmpty.elim
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- The original integer states exist before a quantity candidate is chosen. -/
private def integerStates : SHIGURE.Structure integerStateSignature where
  carrier _ := ℤ
  total x := PEmpty.elim x
  relation x := PEmpty.elim x
  partialDomain x := PEmpty.elim x
  partialValue x := PEmpty.elim x
  quantity x := PEmpty.elim x

/-- The designated-section Law keeps all integer labels and specifies `q(1) = 1`. -/
def integerAlgebraPresentation : Presentation ℤ integerStates where
  Quantity := PUnit
  Domain _ := ℤ
  Law := PUnit
  Input _ := PUnit
  left _ _ := .quantity ⟨PUnit.unit, 1⟩
  right _ _ := .scalar 1

/-- The concrete represented coefficient test has the nonempty base `Spec ℤ`. -/
abbrev integerAlgebraTest := fixedSetIdentityTest (k := ℤ)

/-- The actual constant-set splitting of all integer labels on this test. -/
def integerAlgebraChart := fixedSetCanonicalChart integerAlgebraPresentation integerAlgebraTest

/-- Local splitting comes from that original constant-set chart, with no validity input. -/
theorem integerAlgebraCarriers_locallySplit (j : integerAlgebraPresentation.Quantity) :
    ((fixedSetPrimitiveStructure integerAlgebraPresentation).setCarrier integerAlgebraTest j).IsLocallySplit :=
  integerAlgebraChart.carriers_locallySplit j

/-- The independent identity function on integer labels determines actual original quantity maps. -/
def integerIdentityOriginalQuantities :
    OriginalQuantitiesWithValues (fixedSetQuantityProblem integerAlgebraPresentation)
      integerAlgebraTest integerAlgebraCarriers_locallySplit
      (unitModule integerAlgebraTest.base) :=
  (fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit).symm
    (fun _ x => x)

/-- The independent zero function on the same labels determines another actual quantity family. -/
def integerZeroOriginalQuantities :
    OriginalQuantitiesWithValues (fixedSetQuantityProblem integerAlgebraPresentation)
      integerAlgebraTest integerAlgebraCarriers_locallySplit
      (unitModule integerAlgebraTest.base) :=
  (fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit).symm
    (fun _ _ => 0)

/-- Definition 6.9's all-test predicate holds for identity on the integer labels. -/
theorem integerIdentity_originalLawsHold :
    OriginalLawsHold (fixedSetQuantityProblem integerAlgebraPresentation)
      (fixedSetQuantityProblem_valid integerAlgebraPresentation)
      integerAlgebraTest integerIdentityOriginalQuantities := by
  apply (fixedSetOriginalLawsHold_iff_holds integerAlgebraPresentation
    integerAlgebraCarriers_locallySplit integerIdentityOriginalQuantities).mpr
  change integerAlgebraPresentation.Holds
    ((fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit)
      ((fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit).symm
        (fun _ x => x)))
  rw [Equiv.apply_symm_apply]
  intro l x
  rfl

/-- The original designated-section Law fails at the named integer `1` for zero quantity maps. -/
theorem integerZero_not_originalLawsHold :
    ¬ OriginalLawsHold (fixedSetQuantityProblem integerAlgebraPresentation)
      (fixedSetQuantityProblem_valid integerAlgebraPresentation)
      integerAlgebraTest integerZeroOriginalQuantities := by
  intro h
  have law := (fixedSetOriginalLawsHold_iff_holds integerAlgebraPresentation
    integerAlgebraCarriers_locallySplit integerZeroOriginalQuantities).mp h
  change integerAlgebraPresentation.Holds
    ((fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit)
      ((fixedSetOriginalCandidateEquiv integerAlgebraPresentation integerAlgebraCarriers_locallySplit).symm
        (fun _ _ => 0))) at law
  rw [Equiv.apply_symm_apply] at law
  have impossible := law PUnit.unit PUnit.unit
  exact (by decide : (0 : ℤ) ≠ 1) impossible

/-- The pair differs as actual original sheaf maps, as witnessed by the same all-test Law. -/
theorem integerIdentity_ne_integerZero :
    integerIdentityOriginalQuantities ≠ integerZeroOriginalQuantities := by
  intro h
  exact integerZero_not_originalLawsHold (h ▸ integerIdentity_originalLawsHold)

/-- The actual quantity module is nonzero: its maps distinguish identity and zero on the original labels. -/
theorem integerQuantityCoproduct_id_ne_zero :
    𝟙 (originalQuantityCoproduct (fixedSetQuantityProblem integerAlgebraPresentation)
      integerAlgebraTest integerAlgebraCarriers_locallySplit) ≠ 0 := by
  intro h
  let Q := originalQuantityCoproduct (fixedSetQuantityProblem integerAlgebraPresentation)
    integerAlgebraTest integerAlgebraCarriers_locallySplit
  let e := originalQuantityCoproductHomEquiv (fixedSetQuantityProblem integerAlgebraPresentation)
    integerAlgebraTest integerAlgebraCarriers_locallySplit (unitModule integerAlgebraTest.base)
  have maps_equal : e.symm integerIdentityOriginalQuantities = e.symm integerZeroOriginalQuantities := by
    calc
      _ = (𝟙 Q) ≫ e.symm integerIdentityOriginalQuantities := (Category.id_comp _).symm
      _ = 0 := by rw [h]; exact CategoryTheory.Limits.zero_comp
      _ = (𝟙 Q) ≫ e.symm integerZeroOriginalQuantities := by
        rw [h]
        exact CategoryTheory.Limits.zero_comp.symm
      _ = _ := Category.id_comp _
  exact integerIdentity_ne_integerZero (e.symm.injective maps_equal)

/-- The test supporting both Law outcomes has a genuine point on its arithmetic base. -/
theorem integerAlgebraTest_nonempty : Nonempty integerAlgebraTest.base := inferInstance

end SHIGURE.StackQuantities.Examples
