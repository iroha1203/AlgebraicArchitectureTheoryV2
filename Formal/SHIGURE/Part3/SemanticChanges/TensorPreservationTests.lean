import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples
import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveModelMaps

/-! # Linear preservation tests at the primitive and specified-domain levels

## Implementation notes

A nullary operation selects one in the rational line. The second test uses
the actual whole and zero unary domains, with the same linear identity
transported through the pullback of the identity interpretation.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization

namespace PredicateExamples

/-- The rational constant survives the identity but cannot survive the zero family. -/
theorem primitiveLinear_constant_test :
    PrimitiveLinearPreserves rationalModel.obj rationalModel.obj (fun _ => LinearMap.id) ∧
      ¬ PrimitiveLinearPreserves rationalModel.obj rationalModel.obj (fun _ => 0) := by
  constructor
  · exact ⟨fun _ _ => rfl, fun q => nomatch q⟩
  · intro h
    have bad := h.total () (fun i => nomatch i.2)
    exact zero_ne_one (show (0 : ℚ) = 1 from bad)

end PredicateExamples

namespace NativeGateExamples.Domains

/-- Transport the same independent identity family to a presentation of the
zero-domain target. Its failure is detected before constructing a raw map. -/
private theorem missing_identity_family
    (B : Specified.Models theory Specified.UnaryContextExample.scalars) (e : B = model false) :
    ∃ H : ∀ s, (model true).obj.carrier s →ₗ[ℚ] B.obj.carrier s,
      ¬ ∃ h : model true ⟶ B, (h.hom.val ()).hom = H () := by
  subst B
  exact ⟨fun _ => LinearMap.id, domain_identity_rejected⟩

/-- The full domain supports the identity. Restricting the target to the zero
domain excludes the transported identity under the same interpretation. -/
theorem translated_domain_test :
    Specified.TranslatedPreserves (Specified.Interpretation.id theory)
      (model true) (model true) positive.val ∧
    ∃ H : Specified.CarrierMaps (Specified.Interpretation.id theory) (model true) (model false),
      ¬ Specified.TranslatedPreserves (Specified.Interpretation.id theory)
        (model true) (model false) H := by
  obtain ⟨H, bad⟩ := missing_identity_family _
    (Functor.congr_obj (Specified.theory_identity theory Specified.UnaryContextExample.scalars)
      (model false))
  refine ⟨positive.property, H, fun h => bad ?_⟩
  let p : Specified.PrimitiveModelMap (Specified.Interpretation.id theory)
      (model true) (model false) := ⟨H, h⟩
  exact ⟨p.toModelHom, p.toModelHom_onSort ()⟩

end NativeGateExamples.Domains

end SHIGURE.SemanticChanges.TensorTheory
