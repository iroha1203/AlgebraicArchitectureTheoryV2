import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointEffective
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointReader

/-! # Effective native comparison on the original fppf cover -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U) (τ : equationTheory E ≅ U)
  (hτ : Theory.ofInterpretation a = τ.hom)

local notation "A" => polynomialDescendedModel E rank d cover D

/-- Compatible original local isomorphisms determine a unique global endpoint
with literal recovery on the given cover and whole native recovery on every
test of those same members, keeping the original theory isomorphism.

This supports Corollary 8.9 by combining effective descent from Proposition 7.9 with the two original cover readouts. Compatibility is the original overlap comparison of the local endpoint isomorphisms. -/
theorem originalCoverEndpoint_existsUnique_native
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L) :
    ∃! c : SheafPolynomialEndpointIso a A F,
      (∀ r, originalCoverEndpoint E rank d cover D F a c r = L r) ∧
      ∀ (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r),
        c.toTheoryNativeIso τ.hom hτ Y (g ≫ cover.f r) =
          originalCoverLocalNativeEndpoint E rank d cover D F a τ hτ r (L r) Y g := by
  obtain ⟨c, ⟨normalized, native⟩, unique⟩ :=
    polynomialFixedEndpoint_existsUnique_native E rank d cover D F a τ hτ L compatible
  refine ⟨c, ⟨originalCoverEndpoint_eq_of_normalizedRecovery E rank d cover D F a L c normalized, native⟩, ?_⟩
  intro c' h'
  refine unique c' ⟨?_, h'.2⟩
  intro r
  exact (originalCoverEndpoint_normalizes E rank d cover D F a c' r).symm.trans
    (congrArg (conjugateFixedEndpointSource (polynomialDescendedLocalModelIso E rank d cover D r)) (h'.1 r))

end SHIGURE.PolynomialRealizations
