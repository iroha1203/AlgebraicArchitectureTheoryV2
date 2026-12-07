import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointNative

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

/-- The original compatible local identifications descend uniquely. Reading
that same descended endpoint gives the original whole native isomorphism on
all further tests of the original members, retaining their actual test comparisons.

This supports Corollary 8.9 by applying the fppf effective descent of Proposition 7.9. The two signatures have only total polynomial primitives, and the chosen native theory isomorphism represents the given interpretation. -/
theorem polynomialFixedEndpoint_existsUnique_native
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L) :
    ∃! c : SheafPolynomialEndpointIso a A F,
      (∀ r, c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r) ∧
      ∀ (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r),
        c.toTheoryNativeIso τ.hom hτ Y (g ≫ cover.f r) =
          originalCoverLocalNativeEndpoint E rank d cover D F a τ hτ r (L r) Y g := by
  obtain ⟨c, recovery, unique⟩ := polynomialFixedEndpoint_existsUnique E rank d cover D F a L compatible
  exact ⟨c, ⟨recovery, originalCoverEndpoint_native_recovers E rank d cover D F a τ hτ L c recovery⟩,
    fun c' hc => unique c' hc.1⟩

end SHIGURE.PolynomialRealizations
