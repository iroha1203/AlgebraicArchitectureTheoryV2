import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFineReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointExactRecovery

/-! # Recover the original whole native identification from geometric shared overlaps -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U) (τ : equationTheory E ≅ U)
  (hτ : Theory.ofInterpretation a = τ.hom)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames E rank d cover D F a L
local notation "A" => polynomialDescendedModel E rank d cover D

/-- Test the literal geometric overlap squares of the restrictions of the given original
endpoint family. The resulting unique descent reads that same family on
the original cover and gives its whole native forward and inverse comparison
at every further test, with the original quotient theory arrow. -/
theorem originalEndpoint_existsUnique_of_sharedGeometricOverlaps
    (pairwise : PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a Lᵣ) :
    ∃! c : SheafPolynomialEndpointIso a A F,
      (∀ r, originalCoverEndpoint E rank d cover D F a c r = L r) ∧
      ∀ (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r),
        c.toTheoryNativeIso τ.hom hτ Y (g ≫ cover.f r) =
          originalCoverLocalNativeEndpoint E rank d cover D F a τ hτ r (L r) Y g := by
  obtain ⟨c, same, unique⟩ := originalEndpointFamily_recovers_of_sharedFrameOverlaps E rank d cover D F a L pairwise
  have normalized (r : cover.I₀) :
      c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r :=
    (originalCoverEndpoint_normalizes E rank d cover D F a c r).symm.trans
      (congrArg (conjugateFixedEndpointSource (polynomialDescendedLocalModelIso E rank d cover D r)) (congrFun same r))
  refine ⟨c, ⟨congrFun same, originalCoverEndpoint_native_recovers E rank d cover D F a τ hτ L c normalized⟩, ?_⟩
  exact fun c' hc => unique c' (funext hc.1)

end SHIGURE.PolynomialRealizations
