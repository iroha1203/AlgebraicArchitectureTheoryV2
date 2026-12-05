import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedReadAssembly
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructureExtensionality

/-! # Whole reassembly of every actual mixed comparison model

Theorem 7.6 starts from every model of the written comparison Laws. Complete
endpoint reducts and the added unary functions recover its whole structure.
Only then are its original Laws used to generate primitive preservation for
the read raw maps. Thus the comparison model is not defined as an assembly image.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Fixed mixed models are determined by their whole underlying models; reduct proofs are proof-irrelevant. -/
@[ext] theorem ComparisonFixedModel.ext {f : P ⟶ Q} {D : Structure K}
    {C C' : ComparisonFixedModel f D} (same : C.model = C'.model) : C = C' := by
  cases C
  cases C'
  cases same
  rfl

/-- Theorem 7.6: every actual comparison fixed model is recovered as a whole structure from its read data. -/
theorem readAssembly_eq (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    readAssembly f D C = C.model.obj :=
  eq_of_endpoint_reducts_and_maps f _ _ (readAssembly_carrier f D C)
    (readAssembly_left f D C) (readAssembly_right f D C) (readAssembly_maps f D C)

/-- Every original actual comparison Law generates primitive preservation for all the directly read raw maps. -/
theorem readPreserves (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    PrimitivePreserves (representative f) (readSource f D C).model (readTarget f D C).model
      (completeH f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)) := by
  apply (comparisonTheory_holds_iff_primitivePreserves f D
    (readSource f D C) (readTarget f D C) (readVariableMaps f D C)).mp
  change (comparisonTheory P Q f).Holds (readAssembly f D C)
  rw [readAssembly_eq]
  exact C.model.property

/-- Reassemble the read endpoints and original H using preservation generated from the actual input Laws. -/
def reassemble (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    ComparisonFixedModel f D :=
  assembleComparisonFixedModel f D (readSource f D C) (readTarget f D C)
    (readVariableMaps f D C) (readPreserves f D C)

/-- Reassembly API: its raw structure is exactly the assembly of the original read data. -/
theorem reassemble_obj (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (reassemble f D C).model.obj = readAssembly f D C := rfl

/-- The whole ordinary comparison Model, including its actual Laws, is recovered by reassembly. -/
theorem reassemble_model (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (reassemble f D C).model = C.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact readAssembly_eq f D C

/-- Theorem 7.6 whole-object round trip for every actual comparison fixed model. -/
theorem reassemble_eq (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    reassemble f D C = C :=
  ComparisonFixedModel.ext (reassemble_model f D C)

end SHIGURE.SemanticChanges.LiteralMixed
