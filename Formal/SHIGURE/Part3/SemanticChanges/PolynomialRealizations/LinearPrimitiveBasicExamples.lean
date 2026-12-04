import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual primitive preservation and a natural linear counterexample

Identity is supplied independently at every algebra. Its preservation follows
from the actual identity model arrow. Doubling is also a natural linear family,
but the original nonlinear quantity prevents it from being a semantic change.
-/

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

namespace LinearPrimitiveBasicExamples

open ActualModelExamples

/-- A genuine positive member of the independent natural-linear change type. -/
def identityChange : NaturalLinearPrimitiveChange (Interpretation.identity theory) model model :=
  ⟨identityLinearStateFamily ℤ _, identityLinearStateFamily_preserves ℤ model⟩

/-- The positive instance recovers the original model's carrier identity. -/
theorem identityChange_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : SortName) (x : Fin 1 → S) :
    (identityChange.toModelHom S).hom.onSort s x = x := rfl

/-- All three sort components double independently on every integer algebra. -/
def doublingFamily : NaturalLinearStateFamily ℤ (Interpretation.identity theory).onSort
    (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun S _ _ => (2 : S) • LinearMap.id
             naturality := fun f x j => by
               change f (2 * x j) = 2 * f (x j)
               rw [map_mul, map_ofNat] }

/-- The negative family is still natural and linear; this is its actual state readout. -/
theorem doublingFamily_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : SortName) (x : Fin 1 → S) (j : Fin 1) :
    doublingFamily.app S s x j = 2 * x j := rfl

/-- The actual nonlinear quantity refutes primitive preservation by this linear family. -/
theorem doublingFamily_not_preserves :
    ¬ LinearPreservesAll (Interpretation.identity theory) model model doublingFamily := by
  intro preserves
  let h := (preserves ℤ).toModelHom
  let f : model.evaluate ℤ ⟶ model.evaluate ℤ :=
    h ≫ eqToHom (congrArg (fun F : Model theory ⥤ Model theory => F.obj (model.evaluate ℤ))
      (Interpretation.pullback_identity theory))
  apply no_doubling_modelMap
  refine ⟨f, ?_⟩
  intro x j
  simp only [f, Model.comp_apply, Model.eqToHom_apply]
  rfl

end LinearPrimitiveBasicExamples

end SHIGURE.PolynomialRealizations
