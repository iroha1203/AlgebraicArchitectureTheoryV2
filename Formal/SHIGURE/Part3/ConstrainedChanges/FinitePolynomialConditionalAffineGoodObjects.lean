import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociPoints

/-! # Object predicates and induced presentation equivalences -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
open CategoryTheory

/-- Identify a subtype cut out by an object predicate with the objects of its full subcategory to
retain all comparisons in (8.1). -/
private def subtypeFullObjectEquiv {X : Type*} [Category X] (p : ObjectProperty X) :
    {x : X // p x} ≃ p.FullSubcategory where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.obj,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify the same allowed objects using only their plain value
functions. The original functor formula is consumed by the actual client. -/
def goodValueObjectEquiv {X E : Type*} [Category X] (original value : X → E)
    (formula : ∀ x, original x = value x) (V : Set E) :
    {x : X // value x ∈ V} ≃
      ObjectProperty.FullSubcategory (fun x => original x ∈ V) :=
  (Equiv.subtypeEquivRight (p := fun x => value x ∈ V) (q := fun x => original x ∈ V)
    (fun x => Iff.of_eq (congrArg (fun y => y ∈ V) (formula x).symm))).trans
    (subtypeFullObjectEquiv _)

/-- Object reconstruction yields the original induced-category equivalence;
its inverse laws are checked with the coordinate equivalence still abstract. -/
def inducedObjectEquivalence {C X : Type*} [Category C] (coordinate : X ≃ C) :
    InducedCategory C coordinate ≌ C := by
  let F := inducedFunctor coordinate
  let full := fullyFaithfulInducedFunctor coordinate
  letI : F.IsEquivalence :=
    { full := full.full
      faithful := full.faithful
      essSurj := ⟨fun x => ⟨coordinate.symm x,⟨eqToIso (coordinate.apply_symm_apply x)⟩⟩⟩ }
  exact F.asEquivalence

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
