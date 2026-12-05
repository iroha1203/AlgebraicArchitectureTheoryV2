import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSignature

/-! # Original independent carriers for the literal mixed signature

Construction 7.5 uses the prescribed fixed carrier once. Each other carrier
is the original independently given source or target carrier. Arbitrary raw
maps on the source-variable sorts are interpreted before any preservation
conditions are imposed.

## Implementation notes

The endpoint carrier identifications below are equalities induced by the
original FixedModel reduct equations. Their casts retain the actual original
sets, rather than replacing the endpoints by newly selected isomorphic sets.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The fixed carrier and both nonfixed endpoint carrier families occur literally once. -/
def carrier (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) : SortName P Q → Type u
  | .inl k => D.carrier k
  | .inr (.inl s) => A.model.obj.carrier s.val
  | .inr (.inr t) => B.model.obj.carrier t.val

/-- The shared carrier is precisely the originally prescribed fixed carrier. -/
theorem shared_carrier (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (k : K.SortType) : carrier D A B (sharedSort P Q k) = D.carrier k := rfl

/-- The whole original source carrier is retained, including its fixed reduct cast. -/
theorem left_carrier (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (s : P.theory.signature.SortType) : carrier D A B (leftSort P Q s) = A.model.obj.carrier s := by
  classical
  change carrier D A B (left P.names.val.onSort Q.names.val.onSort s) = _
  by_cases h : s ∈ Set.range P.names.val.onSort
  · obtain ⟨k, rfl⟩ := h
    rw [left_fixed _ _ P.names.property.1]
    exact (A.carrier_eq k).symm
  · rw [left_nonfixed _ _ (⟨s, h⟩ : Nonfixed P.names.val.onSort)]
    rfl

/-- The independently supplied original target carrier is retained in the same way. -/
theorem right_carrier (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (t : Q.theory.signature.SortType) : carrier D A B (rightSort P Q t) = B.model.obj.carrier t := by
  classical
  change carrier D A B (right P.names.val.onSort Q.names.val.onSort t) = _
  by_cases h : t ∈ Set.range Q.names.val.onSort
  · obtain ⟨k, rfl⟩ := h
    rw [right_fixed _ _ Q.names.property.1]
    exact (B.carrier_eq k).symm
  · rw [right_nonfixed _ _ (⟨t, h⟩ : Nonfixed Q.names.val.onSort)]
    rfl

/-- All independent raw functions on the source-variable carriers, without preservation premises. -/
def VariableMaps (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :=
  ∀ s : VariableSort P, A.model.obj.carrier s.val →
    B.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val)

/-- The actual additional-symbol value transports exactly the original raw map value. -/
def mapValue (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (H : VariableMaps f D A B) (s : VariableSort P)
    (x : carrier D A B (leftSort P Q s.val)) :
    carrier D A B (rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val)) :=
  cast (right_carrier D A B _).symm (H s (cast (left_carrier D A B s.val) x))

/-- Reading an added map value in its original target carrier returns the original H value. -/
theorem mapValue_readout (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (H : VariableMaps f D A B) (s : VariableSort P)
    (x : carrier D A B (leftSort P Q s.val)) :
    cast (right_carrier D A B _) (mapValue f D A B H s x) =
      H s (cast (left_carrier D A B s.val) x) := by
  simp only [mapValue, cast_cast, cast_eq]

end SHIGURE.SemanticChanges.LiteralMixed
