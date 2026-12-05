import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModels
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveInterpretationTransport

/-! # Canonical comparison Laws from any compatible actual representative

The original quotient arrow generates its canonical theory. Any compatible
interpretation can verify its Laws: the existing primitive transport casts
exactly the completed original carrier values. No representative or proof
tree becomes additional data of a canonical comparison model.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- API helper for Construction 7.5: existing interpretation transport preserves the same completed raw carrier maps. -/
private theorem completed_preserves_transport (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i j : Interpretation P.theory Q.theory)
    (si : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (sj : Theory.ofInterpretation j = ClosedFixedTheory.Hom.theoryHom f)
    (same : i.Equivalent j)
    (preserves : PrimitivePreserves i A.model B.model (completeHFor f D A B H i si)) :
    PrimitivePreserves j A.model B.model (completeHFor f D A B H j sj) := by
  let original : PrimitiveModelMap i A.model B.model := ⟨completeHFor f D A B H i si, preserves⟩
  let changed := PrimitiveModelMap.transportInterpretation same original
  have raw : changed.onSort = completeHFor f D A B H j sj := by
    funext s x
    simp only [changed, PrimitiveModelMap.transportInterpretation_apply]
    dsimp only [original, PrimitiveModelMap.onSort]
    simp only [completeHFor, cast_cast]
  have result := changed.preserves
  rw [raw] at result
  exact result

/-- Completing the same raw H preserves every primitive for any representative exactly when it does canonically. -/
theorem primitivePreserves_compatible_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    PrimitivePreserves i A.model B.model (completeHFor f D A B H i same) ↔
      PrimitivePreserves (representative f) A.model B.model (completeH f D A B H) := by
  rw [← completeHFor_representative]
  exact ⟨completed_preserves_transport f D A B H i (representative f) same (representative_eq f)
      (representative_equivalent f i same).symm,
    completed_preserves_transport f D A B H (representative f) i (representative_eq f) same
      (representative_equivalent f i same)⟩

/-- Actual generated Law satisfaction on every independent raw assembly is independent of the compatible representative. -/
theorem comparisonTheoryFor_holds_iff_canonical (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    (comparisonTheoryFor P Q f i same).Holds (assembleStructure f D A B H) ↔
      (comparisonTheory P Q f).Holds (assembleStructure f D A B H) :=
  (comparisonTheoryFor_holds_iff_primitivePreserves f D A B H i same).trans
    ((primitivePreserves_compatible_iff f D A B H i same).trans
      (comparisonTheory_holds_iff_primitivePreserves f D A B H).symm)

/-- A compatible representative verifies the actual canonical model without adding that representative to its object data. -/
def assembleComparisonModelFromFor (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (preserves : PrimitivePreserves i A.model B.model (completeHFor f D A B H i same)) :
    Model (comparisonTheory P Q f) :=
  assembleComparisonModel f D A B H ((primitivePreserves_compatible_iff f D A B H i same).mp preserves)

/-- The canonical model retains the original independent endpoints and raw H in its whole structure. -/
theorem assembleComparisonModelFromFor_obj (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (preserves : PrimitivePreserves i A.model B.model (completeHFor f D A B H i same)) :
    (assembleComparisonModelFromFor f D A B H i same preserves).obj = assembleStructure f D A B H := rfl

end SHIGURE.SemanticChanges.LiteralMixed
