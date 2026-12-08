import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointReadout

/-!
# Restrict the original whole family to its actual simultaneous frames

## Implementation notes

Pull the original family back along the actual refinement maps and adjust the target by the
pullback composition comparison. An independently chosen family on the fine cover would lack
the specified coarse component whose whole isomorphism must be recovered.
-/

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
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

/-- Restrict the same whole original identifications, using the original map factorization
and actual pullback composition of the prescribed endpoint. -/
def originalEndpointFamilyOnSharedFrames : SharedEndpointChartFamily E rank d cover D F a :=
  fun i => restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F i) (L i.1)

/-- Both original arrows are the actual whole restriction. -/
theorem originalEndpointFamilyOnSharedFrames_eq
    (i : (sharedEndpointFrameCover E rank d cover D F).I₀) :
    originalEndpointFamilyOnSharedFrames E rank d cover D F a L i =
      restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F i) (L i.1) := rfl

/-- A whole endpoint recovering the original family gives the normalized pullbacks
on the actual shared frame cover. -/
theorem originalEndpointFamily_normalized_readout
    (c : SheafPolynomialEndpointIso a (polynomialDescendedModel E rank d cover D) F)
    (recovers : ∀ r, originalCoverEndpoint E rank d cover D F a c r = L r)
    (i : (sharedEndpointFrameCover E rank d cover D F).I₀) :
    c.pullback ((sharedEndpointFrameCover E rank d cover D F).f i) =
      normalizedSharedEndpoint E rank d cover D F a (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) i := by
  let counit := sharedEndpointRefinedSourceCounit E rank d cover D F i
  let localEndpoint := c.pullback ((sharedEndpointFrameCover E rank d cover D F).f i)
  let restrict := restrictEndpointAlong (A := D.obj i.1) (F := F) (a := a)
    (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F i)
  have chart : originalEndpointFamilyOnSharedFrames E rank d cover D F a L i =
      conjugateFixedEndpointSource counit.symm localEndpoint :=
    (originalEndpointFamilyOnSharedFrames_eq E rank d cover D F a L i).trans
      ((congrArg restrict (recovers i.1)).symm.trans (originalCoverEndpoint_refinement E rank d cover D F a c i))
  exact (conjugateFixedEndpointSource_inverse counit.symm localEndpoint).symm.trans
    (congrArg (conjugateFixedEndpointSource (a := a) counit) chart.symm)

end SHIGURE.PolynomialRealizations
