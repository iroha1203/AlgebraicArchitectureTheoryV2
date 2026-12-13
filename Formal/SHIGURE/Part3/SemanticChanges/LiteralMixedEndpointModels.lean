import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNames
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointReducts

/-! # Independent endpoint Laws on the actual mixed signature

The endpoint theory imposes exactly the renamed source and target Laws.
Additional map symbols remain arbitrary at this stage of Construction 7.5.
The preservation Laws form a subsequent extension of this actual theory.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}}

/-- The actual mixed theory containing just the two independent endpoint Law families. -/
def endpointTheory (P Q : ClosedFixedTheory K) (f : P ⟶ Q) : Theory.{u} where
  signature := signature P Q f
  LawName := P.theory.LawName ⊕ Q.theory.LawName
  law
    | .inl l => (leftNames P Q f).val.law (P.theory.law l)
    | .inr l => (rightNames P Q f).val.law (Q.theory.law l)

/-- The actual mixed endpoint Laws hold exactly when both original reducts satisfy their own Laws. -/
theorem endpointTheory_holds_iff (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (C : Structure (signature P Q f)) :
    (endpointTheory P Q f).Holds C ↔
      P.theory.Holds ((leftNames P Q f).val.restrict C) ∧
        Q.theory.Holds ((rightNames P Q f).val.restrict C) := by
  constructor
  · intro holds
    exact ⟨fun l => ((leftNames P Q f).val.restrict_law_iff C (P.theory.law l)).mpr
      (holds (.inl l)),
      fun l => ((rightNames P Q f).val.restrict_law_iff C (Q.theory.law l)).mpr
        (holds (.inr l))⟩
  · rintro ⟨left, right⟩ (l | l)
    · exact ((leftNames P Q f).val.restrict_law_iff C (P.theory.law l)).mp (left l)
    · exact ((rightNames P Q f).val.restrict_law_iff C (Q.theory.law l)).mp (right l)

/-- Read the independent source model from any actual model of the two endpoint Law families. -/
def leftEndpoint (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (C : Model (endpointTheory P Q f)) :
    Model P.theory :=
  ⟨(leftNames P Q f).val.restrict C.obj, ((endpointTheory_holds_iff P Q f C.obj).mp C.property).1⟩

/-- Read the independent target model without imposing any condition on the added maps. -/
def rightEndpoint (P Q : ClosedFixedTheory K) (f : P ⟶ Q) (C : Model (endpointTheory P Q f)) :
    Model Q.theory :=
  ⟨(rightNames P Q f).val.restrict C.obj, ((endpointTheory_holds_iff P Q f C.obj).mp C.property).2⟩

/-- Construction 7.5 source accessor. Renamed endpoint Laws allow the entire left name reduct of a
mixed model to serve as the source structure. -/
theorem leftEndpoint_obj (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (C : Model (endpointTheory P Q f)) :
    (leftEndpoint P Q f C).obj = (leftNames P Q f).val.restrict C.obj := rfl

/-- The read target is independently the other full named reduct. -/
theorem rightEndpoint_obj (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (C : Model (endpointTheory P Q f)) :
    (rightEndpoint P Q f C).obj = (rightNames P Q f).val.restrict C.obj := rfl

variable {P Q : ClosedFixedTheory K}

/-- The independent original endpoint models satisfy the actual two renamed Law families for every H. -/
def assembleEndpointModel (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    Model (endpointTheory P Q f) :=
  ⟨assembleStructure f D A B H, (endpointTheory_holds_iff P Q f _).mpr (by
    constructor
    · rw [left_reduct]
      exact A.model.property
    · rw [right_reduct]
      exact B.model.property)⟩

/-- The same actual endpoint model has exactly the prescribed whole fixed reduct. -/
def assembleEndpointFixedModel (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    FixedModel (endpointTheory P Q f) (sharedNames P Q f) D :=
  ⟨assembleEndpointModel f D A B H, shared_reduct f D A B H⟩

/-- The actual model retains the complete independent raw structure. -/
theorem assembleEndpointModel_obj (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (assembleEndpointModel f D A B H).obj = assembleStructure f D A B H := rfl

/-- Source readback recovers the entire original model, including its required Law satisfaction. -/
theorem assembleEndpointModel_left (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    leftEndpoint P Q f (assembleEndpointModel f D A B H) = A.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact left_reduct f D A B H

/-- Target readback independently recovers the entire original target model. -/
theorem assembleEndpointModel_right (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    rightEndpoint P Q f (assembleEndpointModel f D A B H) = B.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact right_reduct f D A B H

/-- The fixed-model packaging retains the actual assembled endpoint model. -/
theorem assembleEndpointFixedModel_model (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (assembleEndpointFixedModel f D A B H).model = assembleEndpointModel f D A B H := rfl

end SHIGURE.SemanticChanges.LiteralMixed
