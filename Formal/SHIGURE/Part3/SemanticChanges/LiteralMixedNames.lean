import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedArityLemmas
import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNameIntersections

/-! # All closed endpoint and fixed inclusions of the actual mixed signature

Construction 7.5 embeds both independent endpoint signatures while identifying
their entire specified fixed vocabulary. Every original input position and
result sort is retained, including partial and quantity result sorts.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}}

/-- The original source embeds as a complete closed signature in the mixed signature. -/
def leftNames (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Subsignature P.theory.signature (signature P Q f) :=
  ⟨{ onSort := leftSort P Q
     onTotal := leftTotal P Q
     onRel := left P.names.val.onRel Q.names.val.onRel
     onPartial := left P.names.val.onPartial Q.names.val.onPartial
     onQuantity := left P.names.val.onQuantity Q.names.val.onQuantity
     totalArity := left_totalArity P Q
     relInputs := left_relInputs P Q
     partialArity := left_partialArity P Q
     quantityArity := left_quantityArity P Q }, by
    refine ⟨left_injective _ _, ?_, left_injective _ _, left_injective _ _, left_injective _ _⟩
    intro a b h
    exact left_injective _ _ (Sum.inl.inj h)⟩

/-- The independent original target likewise embeds with every typed primitive family. -/
def rightNames (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Subsignature Q.theory.signature (signature P Q f) :=
  ⟨{ onSort := rightSort P Q
     onTotal := rightTotal P Q
     onRel := right P.names.val.onRel Q.names.val.onRel
     onPartial := right P.names.val.onPartial Q.names.val.onPartial
     onQuantity := right P.names.val.onQuantity Q.names.val.onQuantity
     totalArity := right_totalArity P Q
     relInputs := right_relInputs P Q
     partialArity := right_partialArity P Q
     quantityArity := right_quantityArity P Q }, by
    refine ⟨right_injective _ _, ?_, right_injective _ _, right_injective _ _, right_injective _ _⟩
    intro a b h
    exact right_injective _ _ (Sum.inl.inj h)⟩

/-- The original fixed vocabulary has one literal closed copy in every primitive family. -/
def sharedNames (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Subsignature K (signature P Q f) :=
  ⟨{ onSort := sharedSort P Q
     onTotal := fun k => Sum.inl (Sum.inl k)
     onRel := Sum.inl
     onPartial := Sum.inl
     onQuantity := Sum.inl
     totalArity := fun _ => rfl
     relInputs := fun _ => rfl
     partialArity := fun _ => rfl
     quantityArity := fun _ => rfl }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b h; exact Sum.inl.inj h
    · intro a b h; exact Sum.inl.inj (Sum.inl.inj h)
    · intro a b h; exact Sum.inl.inj h
    · intro a b h; exact Sum.inl.inj h
    · intro a b h; exact Sum.inl.inj h⟩

/-- Equality of the five name functions determines the complete typed-name map. -/
private theorem names_ext {S T : Signature.{u}} (a b : SignatureNames S T)
    (hs : a.onSort = b.onSort) (ht : a.onTotal = b.onTotal)
    (hr : a.onRel = b.onRel) (hp : a.onPartial = b.onPartial)
    (hq : a.onQuantity = b.onQuantity) : a = b := by
  cases a
  cases b
  cases hs
  cases ht
  cases hr
  cases hp
  cases hq
  rfl

/-- All fixed source names, arities included, become exactly the one shared inclusion. -/
theorem left_fixed_names (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    (leftNames P Q f).val.comp P.names.val = (sharedNames P Q f).val := by
  apply names_ext
  · exact funext (left_fixed _ _ P.names.property.1)
  · exact funext (fun k => congrArg Sum.inl (left_fixed _ _ P.names.property.2.1 k))
  · exact funext (left_fixed _ _ P.names.property.2.2.1)
  · exact funext (left_fixed _ _ P.names.property.2.2.2.1)
  · exact funext (left_fixed _ _ P.names.property.2.2.2.2)

/-- The independent target fixed inclusion becomes that same entire shared copy. -/
theorem right_fixed_names (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    (rightNames P Q f).val.comp Q.names.val = (sharedNames P Q f).val := by
  apply names_ext
  · exact funext (right_fixed _ _ Q.names.property.1)
  · exact funext (fun k => congrArg Sum.inl (right_fixed _ _ Q.names.property.2.1 k))
  · exact funext (right_fixed _ _ Q.names.property.2.2.1)
  · exact funext (right_fixed _ _ Q.names.property.2.2.2.1)
  · exact funext (right_fixed _ _ Q.names.property.2.2.2.2)

/-- The two complete fixed-name maps coincide before any preservation Laws are imposed. -/
theorem fixed_names_agree (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    (leftNames P Q f).val.comp P.names.val = (rightNames P Q f).val.comp Q.names.val :=
  (left_fixed_names P Q f).trans (right_fixed_names P Q f).symm

end SHIGURE.SemanticChanges.LiteralMixed
