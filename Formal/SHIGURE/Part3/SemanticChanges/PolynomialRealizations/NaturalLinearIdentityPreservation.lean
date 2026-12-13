import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part1.PullbackComparison

/-! # The identity family preserves the primitives of every natural model -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges ConstrainedChanges.PolynomialNaturalMaps

/-- Identity preserves the original primitive equations of every natural model. -/
theorem identityLinearStateFamily_preserves (R : Type u) [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} (A : NaturalModel R T m) :
    LinearPreservesAll (Interpretation.identity T) A A (identityLinearStateFamily R m) := by
  intro S inst alg
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
  let h : A.evaluate S ⟶ (Interpretation.identity T).pullback.obj (A.evaluate S) :=
    eqToHom (congrArg (fun F : Model T ⥤ Model T => F.obj (A.evaluate S))
      (Interpretation.pullback_identity T).symm)
  refine ⟨h, ?_⟩
  intro s x
  simp only [h, Model.eqToHom_apply, identityLinearStateFamily_apply]
  rfl

end SHIGURE.PolynomialRealizations
