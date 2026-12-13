import Formal.SHIGURE.Part3.SemanticChanges.CopyingParameterizedStateMaps
import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples

/-! # Auxiliary-state projections in native and copying models

The typed vocabulary keeps state, external parameter and observed value as
three distinct sorts. A state comparison fixes the last two carriers and
preserves both the binary parameterized operations and the read quantity.

## Implementation notes

The source and target native models are constructed independently from their
operations and readouts. Their constant realizations are actual copying
models over an arbitrary base scheme. The primitive comparison reads the
original carrier functions back on every sort; no injectivity is used.
The auxiliary-state example specializes the parameter carrier to `PUnit`.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingProjectionExamples
open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

variable {E X O : Type u}

variable {Z : Type u}

/-- The auxiliary-state example has its written operation and first-coordinate readout. -/
def auxiliaryStep (T : E → X → X) (L : E → X → Z → Z) :
    E → X × Z → PUnit.{u+1} → X × Z :=
  fun e x _ => (T e x.1, L e x.1 x.2)

/-- The base state operation ignores the singleton parameter carrier. -/
def baseStep (T : E → X → X) : E → X → PUnit.{u+1} → X := fun e x _ => T e x

/-- The actual native model arrow of the auxiliary-state projection. -/
def auxiliaryModelMap (T : E → X → X) (L : E → X → Z → Z) (o : X → O) :
    model (auxiliaryStep T L) (fun x => o x.1) ⟶ model (baseStep T) o :=
  nativeModelMap (auxiliaryStep T L) (fun x => o x.1) (baseStep T) o Prod.fst
    (fun _ _ _ => rfl) (fun _ => rfl)

/-- The concrete projection satisfies translated preservation in actual copying models. -/
theorem auxiliary_preserves (B : Scheme.{u})
    (T : E → X → X) (L : E → X → Z → Z) (o : X → O) :
    CopyingTheory.TranslatedPreserves (Interpretation.identity (theory E))
      (endpoint B (auxiliaryStep T L) (fun x => o x.1)) (endpoint B (baseStep T) o)
      (rawMaps (auxiliaryStep T L) (fun x => o x.1) (baseStep T) o Prod.fst B) :=
  rawMaps_preserves _ _ _ _ _ B (fun _ _ _ => rfl) (fun _ => rfl)

/-- The native model map is noninjective under the exact auxiliary-state hypotheses. -/
theorem auxiliary_not_injective [Nonempty X]
    (T : E → X → X) (L : E → X → Z → Z) (o : X → O)
    (z₀ z₁ : Z) (different : z₀ ≠ z₁) :
    ¬ Function.Injective ((auxiliaryModelMap T L o).hom.onSort .state) := by
  change ¬ Function.Injective (Prod.fst : X × Z → X)
  exact auxiliaryProjection_not_injective (X := X) z₀ z₁ different

end SHIGURE.SemanticChanges.CopyingProjectionExamples
