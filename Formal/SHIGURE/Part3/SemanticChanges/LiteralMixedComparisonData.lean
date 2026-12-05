import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedReadback

/-! # Independent endpoint and raw-map data for all comparison objects

Theorem 7.6 uses all pairs of independently supplied fixed models and every
raw source-variable map satisfying the already defined primitive equations.
The ordinary dependent sum and subtype below separate the original data
from that explicit condition. No new preservation predicate is introduced.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The full independent endpoint/raw-map data of Theorem 7.6 with the existing primitive equations. -/
abbrev ComparisonData (f : P ⟶ Q) (D : Structure K) :=
  Σ A : P.fixedModels D, Σ B : Q.fixedModels D,
    {H : VariableMaps f D A B //
      PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)}

/-- The independently supplied source of comparison data. -/
def ComparisonData.source {f : P ⟶ Q} {D : Structure K} (X : ComparisonData f D) : P.fixedModels D :=
  X.1

/-- The independently supplied target of comparison data. -/
def ComparisonData.target {f : P ⟶ Q} {D : Structure K} (X : ComparisonData f D) : Q.fixedModels D :=
  X.2.1

/-- The entire original raw-map family stored in comparison data. -/
def ComparisonData.maps {f : P ⟶ Q} {D : Structure K} (X : ComparisonData f D) :
    VariableMaps f D X.source X.target := X.2.2.val

/-- The explicit existing primitive conditions carried by an admissible raw family. -/
theorem ComparisonData.preserves {f : P ⟶ Q} {D : Structure K} (X : ComparisonData f D) :
    PrimitivePreserves (representative f) X.source.model X.target.model
      (completeH f D X.source X.target X.maps) := X.2.2.property

/-- Whole data API: independent endpoint equalities and the entire raw family determine the object. -/
@[ext] theorem ComparisonData.ext {f : P ⟶ Q} {D : Structure K} {X Y : ComparisonData f D}
    (source : X.source = Y.source) (target : X.target = Y.target)
    (maps : HEq X.maps Y.maps) : X = Y := by
  rcases X with ⟨A, B, H, preserves⟩
  rcases Y with ⟨A', B', H', preserves'⟩
  change A = A' at source
  change B = B' at target
  cases source
  cases target
  change HEq H H' at maps
  have same := eq_of_heq maps
  cases same
  rfl

/-- Assemble all independent data into an actual canonical fixed comparison model. -/
def assembleData (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) : ComparisonFixedModel f D :=
  assembleComparisonFixedModel f D X.source X.target X.maps X.preserves

/-- Assembly API: the entire underlying structure uses precisely the original independent data. -/
theorem assembleData_obj (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    (assembleData f D X).model.obj = assembleStructure f D X.source X.target X.maps := rfl

/-- Assembly API: source readback recovers the complete originally supplied fixed model. -/
theorem assembleData_source (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    readSource f D (assembleData f D X) = X.source :=
  readSource_assemble f D X.source X.target X.maps X.preserves

/-- Assembly API: target readback recovers the complete independent target fixed model. -/
theorem assembleData_target (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    readTarget f D (assembleData f D X) = X.target :=
  readTarget_assemble f D X.source X.target X.maps X.preserves

/-- Assembly API: every original raw map is recovered as a whole dependent family. -/
theorem assembleData_maps (f : P ⟶ Q) (D : Structure K) (X : ComparisonData f D) :
    HEq (readVariableMaps f D (assembleData f D X)) X.maps :=
  readVariableMaps_assemble_heq f D X.source X.target X.maps X.preserves

end SHIGURE.SemanticChanges.LiteralMixed
