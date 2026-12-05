import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedAssignments

/-! # Independent raw structures for Construction 7.5

The fixed structure and both original endpoint structures supply every
original primitive interpretation. Arbitrary functions supply the added map
symbols. No preservation condition is required to construct this structure;
the preservation Laws will subsequently select the lawful maps.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Original total operations and independent added maps on the literal mixed carriers. -/
def assembleTotal (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (H : VariableMaps f D A B) :
    (n : (signature P Q f).Total) →
      Assignment (carrier D A B) ((signature P Q f).totalArity n).inputs →
        carrier D A B ((signature P Q f).totalArity n).output
  | .inl (.inl k), xs => D.total k (readAssignment (sharedSort P Q) (shared_carrier D A B) xs)
  | .inl (.inr (.inl b)), xs =>
      cast (left_carrier D A B _).symm
        (A.model.obj.total b.val (readAssignment (leftSort P Q) (left_carrier D A B) xs))
  | .inl (.inr (.inr c)), xs =>
      cast (right_carrier D A B _).symm
        (B.model.obj.total c.val (readAssignment (rightSort P Q) (right_carrier D A B) xs))
  | .inr s, xs => mapValue f D A B H s xs.head

/-- Relations retain the entire original subset, after position-preserving tuple transport. -/
def assembleRelation (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :
    (n : Relation P Q) → Set (Assignment (carrier D A B) (relationInputs P Q n))
  | .inl k => {xs | readAssignment (sharedSort P Q) (shared_carrier D A B) xs ∈ D.relation k}
  | .inr (.inl b) =>
      {xs | readAssignment (leftSort P Q) (left_carrier D A B) xs ∈ A.model.obj.relation b.val}
  | .inr (.inr c) =>
      {xs | readAssignment (rightSort P Q) (right_carrier D A B) xs ∈ B.model.obj.relation c.val}

/-- Every original partial domain is retained as a subset of its full original input space. -/
def assemblePartialDomain (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :
    (n : Partial P Q) → Set (Assignment (carrier D A B) (partialArity P Q n).inputs)
  | .inl k => {xs | readAssignment (sharedSort P Q) (shared_carrier D A B) xs ∈ D.partialDomain k}
  | .inr (.inl b) =>
      {xs | readAssignment (leftSort P Q) (left_carrier D A B) xs ∈ A.model.obj.partialDomain b.val}
  | .inr (.inr c) =>
      {xs | readAssignment (rightSort P Q) (right_carrier D A B) xs ∈ B.model.obj.partialDomain c.val}

/-- Original partial values use the original domain membership proof and result carrier. -/
def assemblePartialValue (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :
    (n : Partial P Q) → assemblePartialDomain D A B n → carrier D A B (partialArity P Q n).output
  | .inl k, xs =>
      D.partialValue k ⟨readAssignment (sharedSort P Q) (shared_carrier D A B) xs.val, xs.property⟩
  | .inr (.inl b), xs =>
      cast (left_carrier D A B _).symm
        (A.model.obj.partialValue b.val
          ⟨readAssignment (leftSort P Q) (left_carrier D A B) xs.val, xs.property⟩)
  | .inr (.inr c), xs =>
      cast (right_carrier D A B _).symm
        (B.model.obj.partialValue c.val
          ⟨readAssignment (rightSort P Q) (right_carrier D A B) xs.val, xs.property⟩)

/-- Both original quantity functions are retained independently of the added maps. -/
def assembleQuantity (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :
    (n : Quantity P Q) → Assignment (carrier D A B) (quantityArity P Q n).inputs →
      carrier D A B (quantityArity P Q n).output
  | .inl k, xs => D.quantity k (readAssignment (sharedSort P Q) (shared_carrier D A B) xs)
  | .inr (.inl b), xs =>
      cast (left_carrier D A B _).symm
        (A.model.obj.quantity b.val (readAssignment (leftSort P Q) (left_carrier D A B) xs))
  | .inr (.inr c), xs =>
      cast (right_carrier D A B _).symm
        (B.model.obj.quantity c.val (readAssignment (rightSort P Q) (right_carrier D A B) xs))

/-- The actual raw mixed structure, constructed from independent endpoints and arbitrary H. -/
def assembleStructure (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (H : VariableMaps f D A B) : Structure (signature P Q f) where
  carrier := carrier D A B
  total := assembleTotal f D A B H
  relation := assembleRelation D A B
  partialDomain := assemblePartialDomain D A B
  partialValue := assemblePartialValue D A B
  quantity := assembleQuantity D A B

/-- Reading an actual added total symbol returns exactly the original independently supplied map. -/
theorem assembleStructure_map_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (s : VariableSort P)
    (xs : Assignment (carrier D A B) [leftSort P Q s.val]) :
    cast (right_carrier D A B _)
        ((assembleStructure f D A B H).total (.inr s) xs) =
      H s (cast (left_carrier D A B s.val) xs.head) :=
  mapValue_readout f D A B H s xs.head

end SHIGURE.SemanticChanges.LiteralMixed
