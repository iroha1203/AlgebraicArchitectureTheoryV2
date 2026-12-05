import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModels

/-! # Reading independent fixed endpoints and raw maps from every mixed model

The first direction in Theorem 7.6 reads the actual additional symbols, rather
than selecting preimages of the assembly constructor. The complete fixed
reduct is generated from the mixed model's original fixed equality and the
commuting named inclusions of Construction 7.5.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The actual fixed mixed models of Construction 7.5, with all original Laws. -/
abbrev ComparisonFixedModel (f : P ⟶ Q) (D : Structure K) :=
  FixedModel (comparisonTheory P Q f) (sharedNames P Q f) D

/-- Theorem 7.6 readout: the whole source fixed reduct follows from the original mixed fixed reduct. -/
def readSource (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) : P.fixedModels D where
  model := comparisonLeftEndpoint f C.model
  fixed := by
    change P.names.val.restrict ((leftNames P Q f).val.restrict C.model.obj) = D
    rw [← SignatureNames.restrict_comp, left_fixed_names]
    exact C.fixed

/-- Theorem 7.6 readout: the independently interpreted target has the same whole prescribed fixed reduct. -/
def readTarget (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) : Q.fixedModels D where
  model := comparisonRightEndpoint f C.model
  fixed := by
    change Q.names.val.restrict ((rightNames P Q f).val.restrict C.model.obj) = D
    rw [← SignatureNames.restrict_comp, right_fixed_names]
    exact C.fixed

/-- Source API: the read fixed model retains the entire original named endpoint model. -/
theorem readSource_model (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readSource f D C).model = comparisonLeftEndpoint f C.model := rfl

/-- Target API: its independently read model is the complete other named endpoint. -/
theorem readTarget_model (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readTarget f D C).model = comparisonRightEndpoint f C.model := rfl

/-- Source carrier API for the original carrier at every original source sort. -/
theorem readSource_carrier (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D)
    (s : P.theory.signature.SortType) :
    (readSource f D C).model.obj.carrier s = C.model.obj.carrier (leftSort P Q s) := rfl

/-- Target carrier API for the independently retained original target carrier. -/
theorem readTarget_carrier (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D)
    (s : Q.theory.signature.SortType) :
    (readTarget f D C).model.obj.carrier s = C.model.obj.carrier (rightSort P Q s) := rfl

/-- Theorem 7.6 reads every raw H directly from the actual unary total symbol; no carrier element is chosen. -/
def readVariableMaps (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    VariableMaps f D (readSource f D C) (readTarget f D C) :=
  fun s x => C.model.obj.total (.inr s) (Assignment.cons x Assignment.empty)

/-- Raw-map API: readout is exactly evaluation of the original added symbol at the original input. -/
theorem readVariableMaps_apply (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D)
    (s : VariableSort P) (x : (readSource f D C).model.obj.carrier s.val) :
    readVariableMaps f D C s x =
      C.model.obj.total (.inr s) (Assignment.cons x Assignment.empty) := rfl

/-- Reading the independent assembly recovers the original raw H value, with precisely the original carrier casts. -/
theorem readVariableMaps_assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H))
    (s : VariableSort P) (x : A.model.obj.carrier s.val) :
    cast (right_carrier D A B _)
        (readVariableMaps f D (assembleComparisonFixedModel f D A B H preserves) s
          (cast (left_carrier D A B s.val).symm x)) = H s x := by
  change cast (right_carrier D A B _)
      ((assembleStructure f D A B H).total (.inr s)
        (Assignment.cons (cast (left_carrier D A B s.val).symm x) Assignment.empty)) = _
  rw [assembleStructure_map_readout]
  simp only [Assignment.head_cons, cast_cast, cast_eq]

end SHIGURE.SemanticChanges.LiteralMixed
