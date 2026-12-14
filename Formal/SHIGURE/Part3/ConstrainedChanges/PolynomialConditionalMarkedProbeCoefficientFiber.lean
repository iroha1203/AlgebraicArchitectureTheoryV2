import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedProbeCoefficientTransport

/-! # Pull back the authored membership condition along scheme coefficients -/

universe u v w

noncomputable section
namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory PolynomialRealizations

/-- Lift coefficient transport to Equation (8.1) using compatibility of evaluation and preservation
of the allowed subset. -/
private def mapEvaluatedCoefficients {D D' : Type*} [Groupoid D] [Groupoid D'] {E E' : Type*}
    (L : D ⥤ D') (source : D ⥤ Discrete E) (target : D' ⥤ Discrete E')
    (valueMap : E → E') (allowed : Set E) (allowed' : Set E')
    (preserves : ∀ value, value ∈ allowed → valueMap value ∈ allowed')
    (readout : ∀ x, (target.obj (L.obj x)).as = valueMap (source.obj x).as) :
    EvaluatedFiber source allowed ⥤ EvaluatedFiber target allowed' :=
  pullbackMap L
    (Discrete.functor (fun value => Discrete.mk (valueMap value)))
    (Discrete.functor (fun value : allowed => Discrete.mk (⟨valueMap value.val, preserves _ value.property⟩ : allowed')))
    (NatIso.ofComponents (fun x => eqToIso (congrArg Discrete.mk (readout x)))
      (fun _ => Subsingleton.elim _ _)) (Iso.refl _)

variable {C : Type v} [Groupoid.{w} C] {X Y : Scheme.{u}} {S : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  (R : C ⥤ LocallyFreePolynomialModels X S)
  (B : LocallyFreePolynomialModels X S) (s : S.signature.SortType) (M : X.Modules) (g : Y ⟶ X)
  {L J k : Type u} [CommRing k]
  (forward : L → EndpointScalarProbe M (B.str.carrier s))
  (reverse : J → EndpointScalarProbe (B.str.carrier s) M)
  (coeff : k →+* Γ(X, ⊤)) (polynomial : MvPolynomial (L ⊕ J) k)

/-- The actual coefficient map transports the authored condition along
with the original marked record and all its comparisons. -/
noncomputable def pullMarkedConditionalFiber
    (allowed : Set Γ(X, ⊤)) (allowed' : Set Γ(Y, ⊤))
    (preserves : ∀ value, value ∈ allowed → g.appTop value ∈ allowed') :=
  mapEvaluatedCoefficients (pullMarkedEndpoint R B s M g)
    (markedEndpointProbeEvaluation R s M B forward reverse coeff polynomial)
    (pulledMarkedProbeEvaluation R B s M g forward reverse coeff polynomial)
    g.appTop allowed allowed' preserves
    (pullMarkedEndpoint_value R B s M g forward reverse coeff polynomial)

end SHIGURE.ConstrainedChanges
