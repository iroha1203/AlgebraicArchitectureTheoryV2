import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNames

/-! # Exact sharing and additional map names in the mixed signature

Construction 7.5 identifies the two original name images exactly at their
common fixed vocabulary, in all five primitive families. The additional total
map symbols are disjoint from both original total-operation images and retain
their source-variable index and original quotient-theory target arity.

The general intersection statements require only the closed inclusions already
in the endpoint theories. Empty-fixed-family consequences are stated separately.
-/

universe u

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}}

/-- Construction 7.5: the actual endpoint sort images meet exactly at a
common fixed sort, using the two original closed sort inclusions. -/
theorem left_sort_eq_right_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.SortType) (b : Q.theory.signature.SortType) :
    (leftNames P Q f).val.onSort a = (rightNames P Q f).val.onSort b ↔
      ∃ k : K.SortType, P.names.val.onSort k = a ∧ Q.names.val.onSort k = b :=
  SharedPrimitiveNames.left_eq_right_iff _ _ P.names.property.1 Q.names.property.1 a b

/-- Construction 7.5: original total-operation images meet exactly at a
fixed total operation, inside the original-operation summand of the signature. -/
theorem left_total_eq_right_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.Total) (b : Q.theory.signature.Total) :
    (leftNames P Q f).val.onTotal a = (rightNames P Q f).val.onTotal b ↔
      ∃ k : K.Total, P.names.val.onTotal k = a ∧ Q.names.val.onTotal k = b := by
  constructor
  · intro same
    exact (SharedPrimitiveNames.left_eq_right_iff _ _
      P.names.property.2.1 Q.names.property.2.1 a b).mp (Sum.inl.inj same)
  · intro fixed
    exact congrArg Sum.inl ((SharedPrimitiveNames.left_eq_right_iff _ _
      P.names.property.2.1 Q.names.property.2.1 a b).mpr fixed)

/-- Construction 7.5: the two relation images share exactly the original
fixed relations, without identifying any additional endpoint relation names. -/
theorem left_rel_eq_right_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.Rel) (b : Q.theory.signature.Rel) :
    (leftNames P Q f).val.onRel a = (rightNames P Q f).val.onRel b ↔
      ∃ k : K.Rel, P.names.val.onRel k = a ∧ Q.names.val.onRel k = b :=
  SharedPrimitiveNames.left_eq_right_iff _ _
    P.names.property.2.2.1 Q.names.property.2.2.1 a b

/-- Construction 7.5: partial-operation image intersection is exactly the
original closed fixed partial-operation family. -/
theorem left_partial_eq_right_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.Partial) (b : Q.theory.signature.Partial) :
    (leftNames P Q f).val.onPartial a = (rightNames P Q f).val.onPartial b ↔
      ∃ k : K.Partial, P.names.val.onPartial k = a ∧ Q.names.val.onPartial k = b :=
  SharedPrimitiveNames.left_eq_right_iff _ _
    P.names.property.2.2.2.1 Q.names.property.2.2.2.1 a b

/-- Construction 7.5: the quantity images share exactly the original fixed
quantity names, with no restrictions on the size of either endpoint family. -/
theorem left_quantity_eq_right_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.Quantity) (b : Q.theory.signature.Quantity) :
    (leftNames P Q f).val.onQuantity a = (rightNames P Q f).val.onQuantity b ↔
      ∃ k : K.Quantity, P.names.val.onQuantity k = a ∧ Q.names.val.onQuantity k = b :=
  SharedPrimitiveNames.left_eq_right_iff _ _
    P.names.property.2.2.2.2 Q.names.property.2.2.2.2 a b

/-- Construction 7.5 consequence: an empty fixed sort family makes the two
actual sort-image subsets disjoint. -/
theorem sort_ranges_disjoint_of_isEmpty [IsEmpty K.SortType]
    (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Disjoint (Set.range (leftNames P Q f).val.onSort)
      (Set.range (rightNames P Q f).val.onSort) := by
  apply Set.disjoint_left.mpr
  intro name ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, same⟩ := hb
  obtain ⟨k, _, _⟩ := (left_sort_eq_right_iff P Q f a b).mp same.symm
  exact isEmptyElim k

/-- Construction 7.5 consequence: the original total-operation images are
disjoint whenever the fixed total-operation family is empty. -/
theorem total_ranges_disjoint_of_isEmpty [IsEmpty K.Total]
    (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Disjoint (Set.range (leftNames P Q f).val.onTotal)
      (Set.range (rightNames P Q f).val.onTotal) := by
  apply Set.disjoint_left.mpr
  intro name ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, same⟩ := hb
  obtain ⟨k, _, _⟩ := (left_total_eq_right_iff P Q f a b).mp same.symm
  exact isEmptyElim k

/-- Construction 7.5 consequence: an empty fixed relation family leaves
the independent endpoint relation images disjoint. -/
theorem rel_ranges_disjoint_of_isEmpty [IsEmpty K.Rel]
    (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Disjoint (Set.range (leftNames P Q f).val.onRel)
      (Set.range (rightNames P Q f).val.onRel) := by
  apply Set.disjoint_left.mpr
  intro name ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, same⟩ := hb
  obtain ⟨k, _, _⟩ := (left_rel_eq_right_iff P Q f a b).mp same.symm
  exact isEmptyElim k

/-- Construction 7.5 consequence: an empty fixed partial-operation family
makes the two actual partial-operation images disjoint. -/
theorem partial_ranges_disjoint_of_isEmpty [IsEmpty K.Partial]
    (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Disjoint (Set.range (leftNames P Q f).val.onPartial)
      (Set.range (rightNames P Q f).val.onPartial) := by
  apply Set.disjoint_left.mpr
  intro name ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, same⟩ := hb
  obtain ⟨k, _, _⟩ := (left_partial_eq_right_iff P Q f a b).mp same.symm
  exact isEmptyElim k

/-- Construction 7.5 consequence: an empty fixed quantity family leaves
the two independent endpoint quantity images disjoint. -/
theorem quantity_ranges_disjoint_of_isEmpty [IsEmpty K.Quantity]
    (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Disjoint (Set.range (leftNames P Q f).val.onQuantity)
      (Set.range (rightNames P Q f).val.onQuantity) := by
  apply Set.disjoint_left.mpr
  intro name ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, same⟩ := hb
  obtain ⟨k, _, _⟩ := (left_quantity_eq_right_iff P Q f a b).mp same.symm
  exact isEmptyElim k

/-- Construction 7.5 API: an original source total-operation name is distinct
from every additional map symbol, by the outer sum constructors. -/
theorem left_total_ne_map_symbol (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (a : P.theory.signature.Total) (s : VariableSort P) :
    (leftNames P Q f).val.onTotal a ≠ Sum.inr s :=
  Sum.inl_ne_inr

/-- Construction 7.5 API: original target total-operation names are likewise
distinct from every additional map symbol. -/
theorem right_total_ne_map_symbol (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (b : Q.theory.signature.Total) (s : VariableSort P) :
    (rightNames P Q f).val.onTotal b ≠ Sum.inr s :=
  Sum.inl_ne_inr

/-- Construction 7.5 API: an added map symbol belongs to no original source
total-operation image, including its shared fixed total operations. -/
theorem map_symbol_not_in_left_total_range (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (s : VariableSort P) :
    (Sum.inr s : (signature P Q f).Total) ∉ Set.range (leftNames P Q f).val.onTotal := by
  rintro ⟨a, same⟩
  exact left_total_ne_map_symbol P Q f a s same

/-- Construction 7.5 API: an added map symbol also belongs to no independent
original target total-operation image. -/
theorem map_symbol_not_in_right_total_range (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (s : VariableSort P) :
    (Sum.inr s : (signature P Q f).Total) ∉ Set.range (rightNames P Q f).val.onTotal := by
  rintro ⟨b, same⟩
  exact right_total_ne_map_symbol P Q f b s same

/-- Construction 7.5 API: the actual additional map-symbol family retains
each original source-variable sort index injectively. -/
theorem map_symbol_injective (P Q : ClosedFixedTheory K) (f : P ⟶ Q) :
    Function.Injective (fun s : VariableSort P => (Sum.inr s : (signature P Q f).Total)) := by
  intro s t same
  exact Sum.inr.inj same

/-- Construction 7.5 API: the added symbol's entire input context is the
single original source-variable sort, read directly from its actual arity. -/
theorem map_symbol_inputs (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (s : VariableSort P) :
    ((signature P Q f).totalArity (Sum.inr s)).inputs = [leftSort P Q s.val] :=
  congrArg Arity.inputs (map_symbol_arity P Q f s)

/-- Construction 7.5 API: the added symbol's result is exactly the independent
target copy of the original quotient-theory arrow's sort image. -/
theorem map_symbol_output (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (s : VariableSort P) :
    ((signature P Q f).totalArity (Sum.inr s)).output =
      rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val) :=
  congrArg Arity.output (map_symbol_arity P Q f s)

end SHIGURE.SemanticChanges.LiteralMixed
