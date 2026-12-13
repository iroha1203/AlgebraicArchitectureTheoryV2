import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointFrameCover
import Formal.SHIGURE.Part2.Schemes.Effective.ProductRefinement
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent

/-!
# Shared affine frames of both original endpoint carriers on a refined fppf cover

## Implementation notes

Use the disjoint union of the two finite sort families at each original cover member. The
pullback of the fixed target and the source member then have frames on a single affine chart,
needed for the same endpoint matrix. Choosing separate covers would create a second
refinement. A whole theory isomorphism is unnecessary for the finite union.
-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)

/-- Keep the two prescribed ranks separate on the sum of sort types for simultaneous frames in
Corollary 8.9. -/
private abbrev sharedRank : sig.SortType ⊕ U.signature.SortType → ℕ :=
  Sum.elim rank n

/-- Pair each descent member with the pulled fixed target to choose one common affine frame cover
for Corollary 8.9. -/
private abbrev sharedCarrier (r : cover.I₀) : sig.SortType ⊕ U.signature.SortType → (cover.X r).Modules :=
  Sum.elim (D.obj r).str.carrier (F.pullback (cover.f r)).str.carrier

omit [Finite sig.SortType] [Finite U.signature.SortType] in
/-- The two models supply local freeness at their respective ranks, enabling the common frame
construction for Corollary 8.9. -/
private theorem sharedCarrierRank (r : cover.I₀) (s : sig.SortType ⊕ U.signature.SortType) :
    IsFiniteLocallyFreeOfRank (sharedCarrier E rank d cover D F r s) (sharedRank (U := U) (n := n) rank s) := by
  cases s with
  | inl s => exact (D.obj r).carrierRank s
  | inr s => exact (F.pullback (cover.f r)).carrierRank s

include E rank d cover D F in
/-- The source and fixed target are framed on the same actual affine open cover of every original member. -/
def sharedEndpointMemberCover (r : cover.I₀) : Scheme.OpenCover (cover.X r) := by
  exact affineFrameOpenCover (sharedCarrier E rank d cover D F r) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F r)

include E rank d cover D F in
/-- The chosen affine members refine the original fppf cover along its original maps. -/
def sharedEndpointFrameCover : FppfCover.{u,max u v} X := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun Y => inferInstanceAs (LocallyOfFinitePresentation (𝟙 Y)) }
  exact cover.bind (fun r => effectiveOpenCoverAsFppf (sharedEndpointMemberCover E rank d cover D F r))

/-- The actual map from a refined chart to its original cover member. -/
def sharedEndpointFrameMap (i : (sharedEndpointFrameCover E rank d cover D F).I₀) :
    (sharedEndpointFrameCover E rank d cover D F).X i ⟶ cover.X i.1 :=
  (sharedEndpointMemberCover E rank d cover D F i.1).f i.2

/-- The refinement keeps the actual factorization of each refined structure map. -/
theorem sharedEndpointFrameMap_comp (i : (sharedEndpointFrameCover E rank d cover D F).I₀) :
    sharedEndpointFrameMap E rank d cover D F i ≫ cover.f i.1 =
      (sharedEndpointFrameCover E rank d cover D F).f i := rfl

/-- The shared chart restricts the original source object, with its chosen actual frame. -/
def sharedEndpointSourceFrame (i : (sharedEndpointFrameCover E rank d cover D F).I₀)
    (s : sig.SortType) :
    Marked.freeModuleSheaf ((sharedEndpointFrameCover E rank d cover D F).X i) (rank s) ≅
      ((D.obj i.1).pullback (sharedEndpointFrameMap E rank d cover D F i)).str.carrier s := by
  exact affineFrameOpenCover_frame (sharedCarrier E rank d cover D F i.1) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F i.1) i.2 (.inl s)

/-- The fixed target uses the same shared chart and the actual composite pullback. -/
def sharedEndpointTargetFrame (i : (sharedEndpointFrameCover E rank d cover D F).I₀)
    (s : U.signature.SortType) :
    Marked.freeModuleSheaf ((sharedEndpointFrameCover E rank d cover D F).X i) (n s) ≅
      (F.pullback ((sharedEndpointFrameCover E rank d cover D F).f i)).str.carrier s := by
  let g := sharedEndpointFrameMap E rank d cover D F i
  let f := cover.f i.1
  exact affineFrameOpenCover_frame (sharedCarrier E rank d cover D F i.1) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F i.1) i.2 (.inr s) ≪≫
      (Scheme.Modules.pullbackComp g f).app (F.str.carrier s)

end SHIGURE.PolynomialRealizations
