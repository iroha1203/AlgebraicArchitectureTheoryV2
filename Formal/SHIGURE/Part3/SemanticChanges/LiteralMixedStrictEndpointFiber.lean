import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomReadback

/-! # The actual mixed-model fiber with both endpoints strictly fixed

Theorem 7.6 fixes the complete original endpoint models by equalities. The
fiber below is a subtype of every actual comparison fixed model, not a
replacement model type or a choice of comparison isomorphisms.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6's strict endpoint fiber inside the entire actual comparison fixed-model type. -/
abbrev StrictEndpointFiber (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :=
  {C : ComparisonFixedModel f D // readSource f D C = A ∧ readTarget f D C = B}

/-- Every lawful raw family gives an actual mixed model in the original strict endpoint fiber. -/
def StrictEndpointFiber.assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    StrictEndpointFiber f D A B :=
  ⟨assembleComparisonFixedModel f D A B H.val H.property,
    readSource_assemble f D A B H.val H.property, readTarget_assemble f D A B H.val H.property⟩

/-- Fiber constructor API: the whole actual fixed model uses the independent original endpoints and raw maps. -/
theorem StrictEndpointFiber.assemble_val (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    (StrictEndpointFiber.assemble f D A B H).val =
      assembleComparisonFixedModel f D A B H.val H.property := rfl

/-- Fiber constructor API: its complete raw structure retains the originally supplied function family. -/
theorem StrictEndpointFiber.assemble_obj (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    (StrictEndpointFiber.assemble f D A B H).val.model.obj = assembleStructure f D A B H.val := rfl

end SHIGURE.SemanticChanges.LiteralMixed
