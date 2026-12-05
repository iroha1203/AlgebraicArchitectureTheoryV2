import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure

/-! # Original primitive readout from the raw literal mixed structure

Construction 7.5 retains the three literal summands of every original
primitive family. These API lemmas insert an arbitrary whole original tuple
and recover its interpretation, including the full partial domain subtype.
Only the original fixed structure, independent endpoints and arbitrary raw
maps are inputs; no preservation Laws are assumed.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5 API: total operation readout on the original tuple space in the shared summand. -/
theorem assembleStructure_shared_total_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.Total)
    (xs : Assignment D.carrier (K.totalArity k).inputs) :
    cast (shared_carrier D A B _)
        ((assembleStructure f D A B H).total (.inl (.inl k))
          (writeAssignment (sharedSort P Q) (shared_carrier D A B) xs)) =
      D.total k xs := by
  simp only [assembleStructure, assembleTotal, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: relation readout on the original tuple space in the shared summand. -/
theorem assembleStructure_shared_relation_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.Rel)
    (xs : Assignment D.carrier (K.relInputs k)) :
    writeAssignment (sharedSort P Q) (shared_carrier D A B) xs ∈
        (assembleStructure f D A B H).relation (.inl k) ↔
      xs ∈ D.relation k := by
  change readAssignment (sharedSort P Q) (shared_carrier D A B)
      (writeAssignment (sharedSort P Q) (shared_carrier D A B) xs) ∈
      D.relation k ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: whole partial-domain readout in the shared summand. -/
theorem assembleStructure_shared_partialDomain_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.Partial)
    (xs : Assignment D.carrier (K.partialArity k).inputs) :
    writeAssignment (sharedSort P Q) (shared_carrier D A B) xs ∈
        (assembleStructure f D A B H).partialDomain (.inl k) ↔
      xs ∈ D.partialDomain k := by
  change readAssignment (sharedSort P Q) (shared_carrier D A B)
      (writeAssignment (sharedSort P Q) (shared_carrier D A B) xs) ∈
      D.partialDomain k ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: quantity readout on the original tuple space in the shared summand. -/
theorem assembleStructure_shared_quantity_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.Quantity)
    (xs : Assignment D.carrier (K.quantityArity k).inputs) :
    cast (shared_carrier D A B _)
        ((assembleStructure f D A B H).quantity (.inl k)
          (writeAssignment (sharedSort P Q) (shared_carrier D A B) xs)) =
      D.quantity k xs := by
  simp only [assembleStructure, assembleQuantity, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: partial values recover the original domain subtype in the shared summand. -/
theorem assembleStructure_shared_partialValue_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.Partial)
    (xs : D.partialDomain k) :
    cast (shared_carrier D A B _)
        ((assembleStructure f D A B H).partialValue (.inl k)
          ⟨writeAssignment (sharedSort P Q) (shared_carrier D A B) xs.val,
            (assembleStructure_shared_partialDomain_readout f D A B H k xs.val).mpr
              xs.property⟩) =
      D.partialValue k xs := by
  simp only [assembleStructure, assemblePartialValue, cast_eq]
  apply congrArg (D.partialValue k)
  apply Subtype.ext
  exact readAssignment_writeAssignment (sharedSort P Q) (shared_carrier D A B) xs.val

/-- Construction 7.5 API: total operation readout on the original tuple space in the left summand. -/
theorem assembleStructure_left_total_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (b : Nonfixed P.names.val.onTotal)
    (xs : Assignment A.model.obj.carrier (P.theory.signature.totalArity b.val).inputs) :
    cast (left_carrier D A B _)
        ((assembleStructure f D A B H).total (.inl (.inr (.inl b)))
          (writeAssignment (leftSort P Q) (left_carrier D A B) xs)) =
      A.model.obj.total b.val xs := by
  simp only [assembleStructure, assembleTotal, cast_cast, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: relation readout on the original tuple space in the left summand. -/
theorem assembleStructure_left_relation_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (b : Nonfixed P.names.val.onRel)
    (xs : Assignment A.model.obj.carrier (P.theory.signature.relInputs b.val)) :
    writeAssignment (leftSort P Q) (left_carrier D A B) xs ∈
        (assembleStructure f D A B H).relation (.inr (.inl b)) ↔
      xs ∈ A.model.obj.relation b.val := by
  change readAssignment (leftSort P Q) (left_carrier D A B)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ∈
      A.model.obj.relation b.val ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: whole partial-domain readout in the left summand. -/
theorem assembleStructure_left_partialDomain_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (b : Nonfixed P.names.val.onPartial)
    (xs : Assignment A.model.obj.carrier (P.theory.signature.partialArity b.val).inputs) :
    writeAssignment (leftSort P Q) (left_carrier D A B) xs ∈
        (assembleStructure f D A B H).partialDomain (.inr (.inl b)) ↔
      xs ∈ A.model.obj.partialDomain b.val := by
  change readAssignment (leftSort P Q) (left_carrier D A B)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ∈
      A.model.obj.partialDomain b.val ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: quantity readout on the original tuple space in the left summand. -/
theorem assembleStructure_left_quantity_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (b : Nonfixed P.names.val.onQuantity)
    (xs : Assignment A.model.obj.carrier (P.theory.signature.quantityArity b.val).inputs) :
    cast (left_carrier D A B _)
        ((assembleStructure f D A B H).quantity (.inr (.inl b))
          (writeAssignment (leftSort P Q) (left_carrier D A B) xs)) =
      A.model.obj.quantity b.val xs := by
  simp only [assembleStructure, assembleQuantity, cast_cast, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: partial values recover the original domain subtype in the left summand. -/
theorem assembleStructure_left_partialValue_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (b : Nonfixed P.names.val.onPartial)
    (xs : A.model.obj.partialDomain b.val) :
    cast (left_carrier D A B _)
        ((assembleStructure f D A B H).partialValue (.inr (.inl b))
          ⟨writeAssignment (leftSort P Q) (left_carrier D A B) xs.val,
            (assembleStructure_left_partialDomain_readout f D A B H b xs.val).mpr
              xs.property⟩) =
      A.model.obj.partialValue b.val xs := by
  simp only [assembleStructure, assemblePartialValue, cast_cast, cast_eq]
  apply congrArg (A.model.obj.partialValue b.val)
  apply Subtype.ext
  exact readAssignment_writeAssignment (leftSort P Q) (left_carrier D A B) xs.val

/-- Construction 7.5 API: total operation readout on the original tuple space in the right summand. -/
theorem assembleStructure_right_total_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (c : Nonfixed Q.names.val.onTotal)
    (xs : Assignment B.model.obj.carrier (Q.theory.signature.totalArity c.val).inputs) :
    cast (right_carrier D A B _)
        ((assembleStructure f D A B H).total (.inl (.inr (.inr c)))
          (writeAssignment (rightSort P Q) (right_carrier D A B) xs)) =
      B.model.obj.total c.val xs := by
  simp only [assembleStructure, assembleTotal, cast_cast, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: relation readout on the original tuple space in the right summand. -/
theorem assembleStructure_right_relation_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (c : Nonfixed Q.names.val.onRel)
    (xs : Assignment B.model.obj.carrier (Q.theory.signature.relInputs c.val)) :
    writeAssignment (rightSort P Q) (right_carrier D A B) xs ∈
        (assembleStructure f D A B H).relation (.inr (.inr c)) ↔
      xs ∈ B.model.obj.relation c.val := by
  change readAssignment (rightSort P Q) (right_carrier D A B)
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs) ∈
      B.model.obj.relation c.val ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: whole partial-domain readout in the right summand. -/
theorem assembleStructure_right_partialDomain_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (c : Nonfixed Q.names.val.onPartial)
    (xs : Assignment B.model.obj.carrier (Q.theory.signature.partialArity c.val).inputs) :
    writeAssignment (rightSort P Q) (right_carrier D A B) xs ∈
        (assembleStructure f D A B H).partialDomain (.inr (.inr c)) ↔
      xs ∈ B.model.obj.partialDomain c.val := by
  change readAssignment (rightSort P Q) (right_carrier D A B)
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs) ∈
      B.model.obj.partialDomain c.val ↔ _
  rw [readAssignment_writeAssignment]

/-- Construction 7.5 API: quantity readout on the original tuple space in the right summand. -/
theorem assembleStructure_right_quantity_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (c : Nonfixed Q.names.val.onQuantity)
    (xs : Assignment B.model.obj.carrier (Q.theory.signature.quantityArity c.val).inputs) :
    cast (right_carrier D A B _)
        ((assembleStructure f D A B H).quantity (.inr (.inr c))
          (writeAssignment (rightSort P Q) (right_carrier D A B) xs)) =
      B.model.obj.quantity c.val xs := by
  simp only [assembleStructure, assembleQuantity, cast_cast, cast_eq,
    readAssignment_writeAssignment]

/-- Construction 7.5 API: partial values recover the original domain subtype in the right summand. -/
theorem assembleStructure_right_partialValue_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (c : Nonfixed Q.names.val.onPartial)
    (xs : B.model.obj.partialDomain c.val) :
    cast (right_carrier D A B _)
        ((assembleStructure f D A B H).partialValue (.inr (.inr c))
          ⟨writeAssignment (rightSort P Q) (right_carrier D A B) xs.val,
            (assembleStructure_right_partialDomain_readout f D A B H c xs.val).mpr
              xs.property⟩) =
      B.model.obj.partialValue c.val xs := by
  simp only [assembleStructure, assemblePartialValue, cast_cast, cast_eq]
  apply congrArg (B.model.obj.partialValue c.val)
  apply Subtype.ext
  exact readAssignment_writeAssignment (rightSort P Q) (right_carrier D A B) xs.val

end SHIGURE.SemanticChanges.LiteralMixed
