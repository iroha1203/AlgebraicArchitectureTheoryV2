import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveEndpointFiber
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples

/-! # Specified identifications affect the actual Hom readout

Two fiber objects below retain literally the same primitive change. Changing
only the specified target identification changes the recovered model arrow.
They therefore have no comparison in the true endpoint fiber, even though
their underlying primitive-change objects agree.
-/

namespace SHIGURE.SemanticChanges.PrimitiveGroupoidExamples

open CategoryTheory SHIGURE.ConstrainedChanges PrimitiveComparisonExamples

/-- The constant-false primitive change with identity endpoint identifications. -/
noncomputable def plainFiber : PrimitiveEndpointFiber interpretation fullModel fullModel :=
  endpointFiberObj (primitiveEndpoints interpretation) (Core.mk fullModel, Core.mk fullModel)
    (change (fun _ => false)) (Iso.refl _)

/-- The same primitive change, with the actual target flip as its identification. -/
noncomputable def twistedFiber : PrimitiveEndpointFiber interpretation fullModel fullModel :=
  endpointFiberObj (primitiveEndpoints interpretation) (Core.mk fullModel, Core.mk fullModel)
    (change (fun _ => false)) ((Iso.refl _).prod (Core.isoMk swap))

/-- The underlying primitive change alone does not distinguish these objects. -/
theorem same_primitive_change : plainFiber.fst = twistedFiber.fst := rfl

/-- Identity identifications read the original constant-false function. -/
theorem plainFiber_readout (s : Bool) (x : Bool) :
    (strictPrimitiveHom plainFiber).hom.onSort s x = false := by
  rw [strictPrimitiveHom_apply]
  rfl

/-- The nonidentity target identification changes the actual recovered arrow. -/
theorem twistedFiber_readout (s : Bool) (x : Bool) :
    (strictPrimitiveHom twistedFiber).hom.onSort s x = true := by
  rw [strictPrimitiveHom_apply]
  rfl

/-- Forgetting the supplied identification would incorrectly add a comparison. -/
theorem no_plain_twisted_comparison : IsEmpty (plainFiber ⟶ twistedFiber) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg (fun h => h.hom.onSort false false) (strictPrimitiveHom_invariant f)
  dsimp only at h
  rw [plainFiber_readout, twistedFiber_readout] at h
  exact Bool.false_ne_true h

/-- The explicit unit normalizes the twisted object inside the actual fiber. -/
noncomputable def twistedNormalization :
    twistedFiber ⟶ primitiveStrictObject interpretation fullModel fullModel
      (strictPrimitiveHom twistedFiber) :=
  ((primitiveEndpointFiberEquivalence interpretation fullModel fullModel).unitIso.app
    twistedFiber).hom

/-- The comparison inverse retains the nonidentity target action of the unit. -/
theorem twistedNormalization_target :
    (PrimitiveComparison.ofHom twistedNormalization.fst).targetIso = swap := by
  rw [primitiveFiberHom_target]
  apply Iso.ext
  change swap.hom ≫ 𝟙 fullModel = swap.hom
  exact Category.comp_id _

/-- The groupoid equivalence reads the same original family as strictification. -/
theorem classified_twisted_value :
    ((primitiveEndpointFiberEquivalence interpretation fullModel fullModel).functor.obj
      twistedFiber).as.hom.onSort false false = true :=
  twistedFiber_readout false false

end SHIGURE.SemanticChanges.PrimitiveGroupoidExamples
