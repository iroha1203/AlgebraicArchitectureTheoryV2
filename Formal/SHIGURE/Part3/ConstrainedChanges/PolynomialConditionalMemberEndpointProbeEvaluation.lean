import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedPulledEndpointProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFrames
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # Original member probes read the same values on the chosen affine charts -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (a : Interpretation (equationTheory E) U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F

variable {P Q k : Type u} [CommRing k]

/-- Identify the pulled-back carrier with the carrier of the pulled-back model. -/
private noncomputable def pulledModelCarrierIso {X Y : Scheme.{u}} (g : Y ⟶ X)
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds T.signature}
    (B : SheafPolynomialModel X T m e) (s : T.signature.SortType) :
    (Scheme.Modules.pullback g).obj (B.str.carrier s) ≅ (B.pullback g).str.carrier s :=
  Iso.refl _

/-- Identify the two successive pullbacks of the carrier with its pullback along the chart map. -/
private noncomputable def composedModelCarrierIso {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X) (factor : g ≫ f = q)
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds T.signature}
    (B : SheafPolynomialModel X T m e) (s : T.signature.SortType) :
    (Scheme.Modules.pullback g).obj ((B.pullback f).str.carrier s) ≅ (B.pullback q).str.carrier s :=
  (Scheme.Modules.pullbackComp g f).app (B.str.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr factor).app (B.str.carrier s)

/-- Evaluate a polynomial probe of the original member by the two actual
matrices on its chosen affine chart. -/
noncomputable def memberEndpointChartProbeValue
    (i : (Cᵣ).I₀) (s : sig.SortType)
    (α : SheafPolynomialEndpointIso a (D.obj i.1) (F.pullback (cover.f i.1)))
    (forward : P → EndpointScalarProbe ((D.obj i.1).str.carrier s)
      ((F.pullback (cover.f i.1)).str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe ((F.pullback (cover.f i.1)).str.carrier (a.onSort s))
      ((D.obj i.1).str.carrier s))
    (coeff : k →+* Γ(cover.X i.1, ⊤)) (p : MvPolynomial (P ⊕ Q) k) : Γ((Cᵣ).X i, ⊤) := by
  let g : (Cᵣ).X i ⟶ cover.X i.1 := sharedEndpointFrameMap E rank d cover D F i
  let sourceFrame := sharedEndpointSourceFrame E rank d cover D F i s
  let targetFrame := sharedEndpointTargetFrame E rank d cover D F i (a.onSort s)
  let sourceIso := pulledModelCarrierIso g (D.obj i.1) s
  let targetIso := composedModelCarrierIso (cover.f i.1) g ((Cᵣ).f i)
    (sharedEndpointFrameMap_comp E rank d cover D F i) F (a.onSort s)
  exact framedPulledEndpointProbeValue g sourceFrame targetFrame sourceIso targetIso
    (α.onSort s) forward reverse coeff p

/-- The polynomial probe on the actual affine chart is the restriction of
the original member value, with the target composition iso retained. -/
theorem memberEndpointChartProbeValue_eq_member
    (i : (Cᵣ).I₀) (s : sig.SortType)
    (α : SheafPolynomialEndpointIso a (D.obj i.1) (F.pullback (cover.f i.1)))
    (forward : P → EndpointScalarProbe ((D.obj i.1).str.carrier s)
      ((F.pullback (cover.f i.1)).str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe ((F.pullback (cover.f i.1)).str.carrier (a.onSort s))
      ((D.obj i.1).str.carrier s))
    (coeff : k →+* Γ(cover.X i.1, ⊤)) (p : MvPolynomial (P ⊕ Q) k) :
    memberEndpointChartProbeValue E rank d cover D F a i s α forward reverse coeff p =
      (sharedEndpointFrameMap E rank d cover D F i).appTop
        (endpointPolynomialProbeValue (α.onSort s) forward reverse coeff p) := by
  unfold memberEndpointChartProbeValue
  exact framedPulledEndpointProbeValue_eq_value _ _ _ _ _ _ _ _ _ _

end SHIGURE.PolynomialRealizations
