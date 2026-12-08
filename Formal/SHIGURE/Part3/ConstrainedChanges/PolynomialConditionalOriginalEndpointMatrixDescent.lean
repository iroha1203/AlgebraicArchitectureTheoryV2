import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointGeometricDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatumFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMatrixOverlap

/-! # Recover the original whole native identification from shared-frame matrix tests -/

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
local notation "sframe" => refinedDatumSourceFrame E rank d cover D F
local notation "tframe" => sharedEndpointTargetFrame E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D

/-- Test the actual matrix squares of the restrictions of the given original
endpoint family. The resulting unique descent reads that same family on
the original cover and gives its whole native forward and inverse comparison
at every further test, with the original quotient theory arrow. -/
theorem originalEndpoint_existsUnique_of_sharedMatrixOverlaps
    (checks : PolynomialFixedEndpointMatrixCompatible E rank d Cᵣ Dᵣ F a Lᵣ sframe tframe) :
    ∃! c : SheafPolynomialEndpointIso a A F,
      (∀ r, originalCoverEndpoint E rank d cover D F a c r = L r) ∧
      ∀ (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r),
        c.toTheoryNativeIso τ.hom hτ Y (g ≫ cover.f r) =
          originalCoverLocalNativeEndpoint E rank d cover D F a τ hτ r (L r) Y g := by
  exact originalEndpoint_existsUnique_of_sharedGeometricOverlaps E rank d cover D F a τ hτ L
    ((polynomialFixedEndpointMatrixCompatible_iff E rank d Cᵣ Dᵣ F a Lᵣ sframe tframe).mp checks)

end SHIGURE.PolynomialRealizations
