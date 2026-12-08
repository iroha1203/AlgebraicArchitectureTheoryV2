import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorDataIsoNativeConsumers

/-!
A named tensor data isomorphism changes the fixed fiber and conjugates each
whole native map by its constructed model isomorphisms.

## Implementation notes

Use the conjugation functor on strict fibers along the actual data isomorphism. The ordinary
inclusion then records the underlying model comparison. Transport along datum equality would
only express the special case of an equality comparison.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
  (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
  {D E : TensorStructure R K} (e : D ≅ E)

/-- Refix all models and all maps at the independently specified target data. -/
def rebase : FixedModels (P := P) names R D ⥤ FixedModels (P := P) names R E :=
  NativeFixedReduct.conjugateFiberMaps (fixedReduct (P := P) names R) e
    (rebasePoint names R e)

/-- The comparison is the actual native model iso, natural on all original maps. -/
def rebaseInclusion : Functor.Fiber.fiberInclusion ≅
    rebase names R e ⋙ Functor.Fiber.fiberInclusion :=
  NativeFixedReduct.conjugateFiberInclusion (fixedReduct (P := P) names R) e
    (rebasePoint names R e)

/-- Every refixed map is the conjugate of the entire original native map. -/
theorem rebase_map {A B : FixedModels (P := P) names R D} (h : A ⟶ B) :
    ((rebase names R e).map h).val =
      (rebasePoint names R e A).2.val.inv ≫ h.val ≫ (rebasePoint names R e B).2.val.hom :=
  rfl

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
