import Formal.SHIGURE.Part2.StackQuantities.QuantityLaws

/-! # A nondegenerate pair for the universal designated-section Law

The same rank-one integer module and designated section support a lawful
identity quantity and an unlawful zero quantity. The existing semantic
comparison retains every coefficient algebra in both statements.
-/

namespace SHIGURE.StackQuantities.Examples

open CategoryTheory

noncomputable section

/-- The fixed nonzero rank-one module for both quantity candidates. -/
abbrev integerModule := ModuleCat.of ℤ ℤ

/-- The identity quantity satisfies the written Law at the designated section one. -/
theorem identityQuantity_universallyHolds :
    (sectionExampleLaws integerModule).UniversallyHolds
      (sectionExampleOperations integerModule (1 : ℤ))
      (sectionExampleSetOperations integerModule) sectionExampleQuantities
      (sectionExampleCandidate integerModule (1 : ℤ) LinearMap.id) :=
  (sectionExample_holds_iff integerModule (1 : ℤ) LinearMap.id).mpr rfl

/-- The zero quantity on the same carrier fails that same universal written Law. -/
theorem zeroQuantity_not_universallyHolds :
    ¬ (sectionExampleLaws integerModule).UniversallyHolds
      (sectionExampleOperations integerModule (1 : ℤ))
      (sectionExampleSetOperations integerModule) sectionExampleQuantities
      (sectionExampleCandidate integerModule (1 : ℤ) 0) := by
  intro h
  have impossible := (sectionExample_holds_iff integerModule (1 : ℤ) 0).mp h
  exact (by decide : (0 : ℤ) ≠ 1) impossible

end

end SHIGURE.StackQuantities.Examples
