import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback

/-! # Reassembly of the data read from an arbitrary actual mixed model

Theorem 7.6 retains the shared carrier and both independent endpoint carriers.
This intermediate structure uses only the original model's readout data; no
preservation certificate or chosen preimage of the assembly map is supplied.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The raw assembly read from every actual comparison fixed model in Theorem 7.6. -/
def readAssembly (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    Structure (signature P Q f) :=
  assembleStructure f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)

/-- Carrier API: reassembly uses the exact original carrier family, including every shared fixed carrier. -/
theorem readAssembly_carrier (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readAssembly f D C).carrier = C.model.obj.carrier := by
  funext s
  cases s with
  | inl k => exact (C.carrier_eq k).symm
  | inr s =>
    cases s with
    | inl s =>
      change C.model.obj.carrier (leftSort P Q s.val) = _
      rw [leftSort, left_nonfixed]
    | inr t =>
      change C.model.obj.carrier (rightSort P Q t.val) = _
      rw [rightSort, right_nonfixed]

/-- Source API: the entire original source reduct survives reading and raw reassembly. -/
theorem readAssembly_left (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (leftNames P Q f).val.restrict (readAssembly f D C) =
      (leftNames P Q f).val.restrict C.model.obj :=
  left_reduct f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)

/-- Target API: the complete independently read target reduct also survives raw reassembly. -/
theorem readAssembly_right (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (rightNames P Q f).val.restrict (readAssembly f D C) =
      (rightNames P Q f).val.restrict C.model.obj :=
  right_reduct f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)

/-- Reassembly helper: transport of every input and output determines the entire original total function. -/
private theorem total_heq_of_readback {S : Signature.{u}} (U V : Structure S)
    (carriers : U.carrier = V.carrier) (n : S.Total)
    (values : ∀ xs : Assignment V.carrier (S.totalArity n).inputs,
      cast (congrFun carriers _)
          (U.total n (xs.map (fun s => cast (congrFun carriers.symm s)))) = V.total n xs) :
    HEq (U.total n) (V.total n) := by
  cases U
  cases V
  cases carriers
  apply heq_of_eq
  funext xs
  simpa only [cast_eq, Assignment.map_id] using values xs

/-- Every added total function survives reassembly, on its entire original unary input space. -/
theorem readAssembly_maps (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D)
    (s : VariableSort P) :
    HEq ((readAssembly f D C).total (.inr s)) (C.model.obj.total (.inr s)) := by
  apply total_heq_of_readback (readAssembly f D C) C.model.obj (readAssembly_carrier f D C) (.inr s)
  intro xs
  change cast (right_carrier D (readSource f D C) (readTarget f D C) _)
      ((assembleStructure f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)).total
        (.inr s) (xs.map (fun t => cast (congrFun (readAssembly_carrier f D C).symm t)))) = _
  rw [assembleStructure_map_readout]
  have head :
      cast (left_carrier D (readSource f D C) (readTarget f D C) s.val)
        ((xs.map (fun t => cast (congrFun (readAssembly_carrier f D C).symm t))).head) = xs.head := by
    change cast _ (cast _ xs.head) = xs.head
    simp only [cast_cast, cast_eq]
  erw [head]
  rw [readVariableMaps_apply]
  congr 1
  rw [← Assignment.eq_empty xs.tail]
  exact Assignment.cons_head_tail xs

end SHIGURE.SemanticChanges.LiteralMixed
