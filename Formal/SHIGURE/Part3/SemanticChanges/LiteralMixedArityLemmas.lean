import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSignature

/-! # Original arities inside the literal mixed signature

Construction 7.5 retains every input position and the result sort of each
original primitive. On the fixed summand this follows from the closed
`Subsignature` arity equations, including the output equation. On either
nonfixed summand it follows directly from the original endpoint arity.
-/

universe u

namespace SHIGURE.SemanticChanges.LiteralMixed

variable {K : Signature.{u}}

/-- Construction 7.5 API: the original closed source inclusion identifies
each fixed sort with its single shared copy. -/
theorem leftSort_fixed (P Q : ClosedFixedTheory K) (s : K.SortType) :
    leftSort P Q (P.names.val.onSort s) = sharedSort P Q s :=
  SharedPrimitiveNames.left_fixed _ _ P.names.property.1 s

/-- Construction 7.5 API: the original closed target inclusion selects
that same shared fixed sort. -/
theorem rightSort_fixed (P Q : ClosedFixedTheory K) (s : K.SortType) :
    rightSort P Q (Q.names.val.onSort s) = sharedSort P Q s :=
  SharedPrimitiveNames.right_fixed _ _ Q.names.property.1 s

/-- List API used for the input positions of fixed primitive declarations. -/
private theorem mapInputs_fixed {A B C : Type u} (fixed : A → B) (view : B → C)
    (shared : A → C) (same : ∀ s, view (fixed s) = shared s) (inputs : List A) :
    (inputs.map fixed).map view = inputs.map shared := by
  rw [List.map_map]
  exact congrArg (fun f : A → C => inputs.map f) (funext same)

/-- Construction 7.5 API: agreement on fixed sorts preserves both the entire
ordered input list and the result sort under two stages of arity reindexing. -/
theorem mapArity_fixed {A B C : Type u} (fixed : A → B) (view : B → C)
    (shared : A → C) (same : ∀ s, view (fixed s) = shared s) (a : Arity A) :
    mapArity view (mapArity fixed a) = mapArity shared a := by
  cases a with
  | mk inputs output =>
    change Arity.mk ((inputs.map fixed).map view) (view (fixed output)) =
      Arity.mk (inputs.map shared) (shared output)
    rw [mapInputs_fixed fixed view shared same, same output]

/-- Construction 7.5: each original source total operation retains its whole
arity; the fixed case uses the original closed subsignature equation. -/
theorem left_totalArity (P Q : ClosedFixedTheory K) (b : P.theory.signature.Total) :
    mapArity (leftSort P Q) (P.theory.signature.totalArity b) =
      originalTotalArity P Q
        (SharedPrimitiveNames.left P.names.val.onTotal Q.names.val.onTotal b) := by
  classical
  by_cases hb : b ∈ Set.range P.names.val.onTotal
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.left_fixed _ _ P.names.property.2.1]
    change mapArity (leftSort P Q)
        (P.theory.signature.totalArity (P.names.val.onTotal k)) =
      mapArity (sharedSort P Q) (K.totalArity k)
    rw [← P.names.val.totalArity k]
    exact mapArity_fixed _ _ _ (leftSort_fixed P Q) _
  · rw [SharedPrimitiveNames.left_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: each independently named target total operation retains
its whole arity, including the output sort of fixed operations. -/
theorem right_totalArity (P Q : ClosedFixedTheory K) (b : Q.theory.signature.Total) :
    mapArity (rightSort P Q) (Q.theory.signature.totalArity b) =
      originalTotalArity P Q
        (SharedPrimitiveNames.right P.names.val.onTotal Q.names.val.onTotal b) := by
  classical
  by_cases hb : b ∈ Set.range Q.names.val.onTotal
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.right_fixed _ _ Q.names.property.2.1]
    change mapArity (rightSort P Q)
        (Q.theory.signature.totalArity (Q.names.val.onTotal k)) =
      mapArity (sharedSort P Q) (K.totalArity k)
    rw [← Q.names.val.totalArity k]
    exact mapArity_fixed _ _ _ (rightSort_fixed P Q) _
  · rw [SharedPrimitiveNames.right_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: original source partial operations keep all input and
result sorts, using closed fixed arities on the shared summand. -/
theorem left_partialArity (P Q : ClosedFixedTheory K) (b : P.theory.signature.Partial) :
    mapArity (leftSort P Q) (P.theory.signature.partialArity b) =
      partialArity P Q
        (SharedPrimitiveNames.left P.names.val.onPartial Q.names.val.onPartial b) := by
  classical
  by_cases hb : b ∈ Set.range P.names.val.onPartial
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.left_fixed _ _ P.names.property.2.2.2.1]
    change mapArity (leftSort P Q)
        (P.theory.signature.partialArity (P.names.val.onPartial k)) =
      mapArity (sharedSort P Q) (K.partialArity k)
    rw [← P.names.val.partialArity k]
    exact mapArity_fixed _ _ _ (leftSort_fixed P Q) _
  · rw [SharedPrimitiveNames.left_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: original target partial operations independently keep
their full input and result arities. -/
theorem right_partialArity (P Q : ClosedFixedTheory K) (b : Q.theory.signature.Partial) :
    mapArity (rightSort P Q) (Q.theory.signature.partialArity b) =
      partialArity P Q
        (SharedPrimitiveNames.right P.names.val.onPartial Q.names.val.onPartial b) := by
  classical
  by_cases hb : b ∈ Set.range Q.names.val.onPartial
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.right_fixed _ _ Q.names.property.2.2.2.1]
    change mapArity (rightSort P Q)
        (Q.theory.signature.partialArity (Q.names.val.onPartial k)) =
      mapArity (sharedSort P Q) (K.partialArity k)
    rw [← Q.names.val.partialArity k]
    exact mapArity_fixed _ _ _ (rightSort_fixed P Q) _
  · rw [SharedPrimitiveNames.right_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: original source quantities retain their whole arity,
including fixed value sorts from the original closed inclusion. -/
theorem left_quantityArity (P Q : ClosedFixedTheory K) (b : P.theory.signature.Quantity) :
    mapArity (leftSort P Q) (P.theory.signature.quantityArity b) =
      quantityArity P Q
        (SharedPrimitiveNames.left P.names.val.onQuantity Q.names.val.onQuantity b) := by
  classical
  by_cases hb : b ∈ Set.range P.names.val.onQuantity
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.left_fixed _ _ P.names.property.2.2.2.2]
    change mapArity (leftSort P Q)
        (P.theory.signature.quantityArity (P.names.val.onQuantity k)) =
      mapArity (sharedSort P Q) (K.quantityArity k)
    rw [← P.names.val.quantityArity k]
    exact mapArity_fixed _ _ _ (leftSort_fixed P Q) _
  · rw [SharedPrimitiveNames.left_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: original target quantities independently retain all
input sorts and their original result sort. -/
theorem right_quantityArity (P Q : ClosedFixedTheory K) (b : Q.theory.signature.Quantity) :
    mapArity (rightSort P Q) (Q.theory.signature.quantityArity b) =
      quantityArity P Q
        (SharedPrimitiveNames.right P.names.val.onQuantity Q.names.val.onQuantity b) := by
  classical
  by_cases hb : b ∈ Set.range Q.names.val.onQuantity
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.right_fixed _ _ Q.names.property.2.2.2.2]
    change mapArity (rightSort P Q)
        (Q.theory.signature.quantityArity (Q.names.val.onQuantity k)) =
      mapArity (sharedSort P Q) (K.quantityArity k)
    rw [← Q.names.val.quantityArity k]
    exact mapArity_fixed _ _ _ (rightSort_fixed P Q) _
  · rw [SharedPrimitiveNames.right_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: every original source relation retains its entire input
context in order, using the fixed subsignature's original context equation. -/
theorem left_relInputs (P Q : ClosedFixedTheory K) (b : P.theory.signature.Rel) :
    (P.theory.signature.relInputs b).map (leftSort P Q) =
      relationInputs P Q
        (SharedPrimitiveNames.left P.names.val.onRel Q.names.val.onRel b) := by
  classical
  by_cases hb : b ∈ Set.range P.names.val.onRel
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.left_fixed _ _ P.names.property.2.2.1]
    change (P.theory.signature.relInputs (P.names.val.onRel k)).map (leftSort P Q) =
      (K.relInputs k).map (sharedSort P Q)
    rw [← P.names.val.relInputs k]
    exact mapInputs_fixed _ _ _ (leftSort_fixed P Q) _
  · rw [SharedPrimitiveNames.left_nonfixed _ _ ⟨b, hb⟩]
    rfl

/-- Construction 7.5: every independently named target relation retains its
original input context, including the shared fixed relation contexts. -/
theorem right_relInputs (P Q : ClosedFixedTheory K) (b : Q.theory.signature.Rel) :
    (Q.theory.signature.relInputs b).map (rightSort P Q) =
      relationInputs P Q
        (SharedPrimitiveNames.right P.names.val.onRel Q.names.val.onRel b) := by
  classical
  by_cases hb : b ∈ Set.range Q.names.val.onRel
  · obtain ⟨k, rfl⟩ := hb
    rw [SharedPrimitiveNames.right_fixed _ _ Q.names.property.2.2.1]
    change (Q.theory.signature.relInputs (Q.names.val.onRel k)).map (rightSort P Q) =
      (K.relInputs k).map (sharedSort P Q)
    rw [← Q.names.val.relInputs k]
    exact mapInputs_fixed _ _ _ (rightSort_fixed P Q) _
  · rw [SharedPrimitiveNames.right_nonfixed _ _ ⟨b, hb⟩]
    rfl

end SHIGURE.SemanticChanges.LiteralMixed
