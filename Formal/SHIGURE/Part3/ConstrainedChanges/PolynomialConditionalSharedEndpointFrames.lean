import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointFrameCover
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent

/-! # Shared affine frames of both original endpoint carriers on a refined fppf cover -/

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
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (τ : equationTheory E ≅ U)

private abbrev sharedRank : sig.SortType ⊕ U.signature.SortType → ℕ :=
  Sum.elim rank n

private abbrev sharedCarrier (r : cover.I₀) : sig.SortType ⊕ U.signature.SortType → (cover.X r).Modules :=
  Sum.elim (D.obj r).str.carrier (F.pullback (cover.f r)).str.carrier

private theorem sharedCarrierRank (r : cover.I₀) (s : sig.SortType ⊕ U.signature.SortType) :
    IsFiniteLocallyFreeOfRank (sharedCarrier E rank d cover D F r s) (sharedRank (U := U) (n := n) rank s) := by
  cases s with
  | inl s => exact (D.obj r).carrierRank s
  | inr s => exact (F.pullback (cover.f r)).carrierRank s

include E rank d cover D F τ in
/-- The source and fixed target are framed on the same actual affine open cover of every original member. -/
def sharedEndpointMemberCover (r : cover.I₀) : Scheme.OpenCover (cover.X r) := by
  letI : Finite U.signature.SortType := endpointTheory_sortFinite τ
  exact affineFrameOpenCover (sharedCarrier E rank d cover D F r) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F r)

include E rank d cover D F τ in
/-- The chosen affine members refine the original fppf cover along its original maps. -/
def sharedEndpointFrameCover : FppfCover.{u,max u v} X := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun Y => inferInstanceAs (LocallyOfFinitePresentation (𝟙 Y)) }
  exact cover.bind (fun r => effectiveOpenCoverAsFppf (sharedEndpointMemberCover E rank d cover D F τ r))

/-- The actual map from a refined chart to its original cover member. -/
def sharedEndpointFrameMap (i : (sharedEndpointFrameCover E rank d cover D F τ).I₀) :
    (sharedEndpointFrameCover E rank d cover D F τ).X i ⟶ cover.X i.1 :=
  (sharedEndpointMemberCover E rank d cover D F τ i.1).f i.2

/-- The refinement keeps the actual factorization of each refined structure map. -/
theorem sharedEndpointFrameMap_comp (i : (sharedEndpointFrameCover E rank d cover D F τ).I₀) :
    sharedEndpointFrameMap E rank d cover D F τ i ≫ cover.f i.1 =
      (sharedEndpointFrameCover E rank d cover D F τ).f i := rfl

/-- The shared chart restricts the original source object, with its chosen actual frame. -/
def sharedEndpointSourceFrame (i : (sharedEndpointFrameCover E rank d cover D F τ).I₀)
    (s : sig.SortType) :
    Marked.freeModuleSheaf ((sharedEndpointFrameCover E rank d cover D F τ).X i) (rank s) ≅
      ((D.obj i.1).pullback (sharedEndpointFrameMap E rank d cover D F τ i)).str.carrier s := by
  letI : Finite U.signature.SortType := endpointTheory_sortFinite τ
  exact affineFrameOpenCover_frame (sharedCarrier E rank d cover D F i.1) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F i.1) i.2 (.inl s)

/-- The fixed target uses the same shared chart and the actual composite pullback. -/
def sharedEndpointTargetFrame (i : (sharedEndpointFrameCover E rank d cover D F τ).I₀)
    (s : U.signature.SortType) :
    Marked.freeModuleSheaf ((sharedEndpointFrameCover E rank d cover D F τ).X i) (n s) ≅
      (F.pullback ((sharedEndpointFrameCover E rank d cover D F τ).f i)).str.carrier s := by
  letI : Finite U.signature.SortType := endpointTheory_sortFinite τ
  let g := sharedEndpointFrameMap E rank d cover D F τ i
  let f := cover.f i.1
  exact affineFrameOpenCover_frame (sharedCarrier E rank d cover D F i.1) (sharedRank (U := U) (n := n) rank)
    (sharedCarrierRank E rank d cover D F i.1) i.2 (.inr s) ≪≫
      (Scheme.Modules.pullbackComp g f).app (F.str.carrier s)

end SHIGURE.PolynomialRealizations
