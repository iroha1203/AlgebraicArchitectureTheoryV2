import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonData
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelRoundtrip

/-! # All actual comparison models and all independent preserving raw data

The object correspondence in Theorem 7.6 is an explicit equivalence. Its
domain is the existing actual comparison FixedModel type, not an assembly
image. The forward map reads original symbols, and its preservation proof
comes from the input's actual Laws after whole structure recovery.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Read every actual comparison fixed model as independently retained endpoints and its original raw maps. -/
def readData (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) : ComparisonData f D :=
  ⟨readSource f D C, readTarget f D C, readVariableMaps f D C, readPreserves f D C⟩

/-- Read-data API: the source is precisely the whole original named source fixed model. -/
theorem readData_source (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readData f D C).source = readSource f D C := rfl

/-- Read-data API: the target is the independently interpreted whole original target fixed model. -/
theorem readData_target (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readData f D C).target = readTarget f D C := rfl

/-- Read-data API: the map family consists exactly of the actual original added-symbol values. -/
theorem readData_maps (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readData f D C).maps = readVariableMaps f D C := rfl

/-- Theorem 7.6: reading and assembling recovers every actual mixed fixed model in its entirety. -/
theorem assembleData_readData (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    assembleData f D (readData f D C) = C :=
  reassemble_eq f D C

/-- Theorem 7.6: assembling and reading recovers all independent endpoints and the entire original raw family. -/
theorem readData_assembleData (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    readData f D (assembleData f D X) = X := by
  apply ComparisonData.ext
  · exact assembleData_source f D X
  · exact assembleData_target f D X
  · exact assembleData_maps f D X

/-- Theorem 7.6 object equivalence for all actual mixed models and all independently supplied preserving raw data. -/
def comparisonDataEquiv (f : P ⟶ Q) (D : Structure K) :
    ComparisonFixedModel f D ≃ ComparisonData f D where
  toFun := readData f D
  invFun := assembleData f D
  left_inv := assembleData_readData f D
  right_inv := readData_assembleData f D

/-- Equivalence API: its forward map is the direct actual-symbol readout. -/
theorem comparisonDataEquiv_apply (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    comparisonDataEquiv f D C = readData f D C := rfl

/-- Equivalence API: its inverse uses exactly the original independent assembly constructor. -/
theorem comparisonDataEquiv_symm_apply (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    (comparisonDataEquiv f D).symm X = assembleData f D X := rfl

end SHIGURE.SemanticChanges.LiteralMixed
