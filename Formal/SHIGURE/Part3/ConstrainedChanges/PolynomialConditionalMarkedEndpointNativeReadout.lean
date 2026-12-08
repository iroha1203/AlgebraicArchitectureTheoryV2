import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedEndpointEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNativeEndpointProbeEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # The original native isomorphism in the evaluated marked endpoint fiber -/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SemanticChanges PolynomialRealizations

variable {C : Type v} [Groupoid.{w} C] {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m d} {F : SheafPolynomialModel X T n e}
  {a : Interpretation S T} (R : C ⥤ LocallyFreePolynomialModels X S) (s : S.signature.SortType)

local notation "K" => LocallyFreePolynomialModels.carrier (X := X) (T := S) s
local notation "M" => A.str.carrier s
local notation "B" => LocallyFreePolynomialModels.interpretationPullback a
  (LocallyFreePolynomialModels.ofBounded F)

/-- Assemble the original record and the same whole native endpoint. The
source mark is the actual carrier identification of the displayed record. -/
def boundedMarkedEndpointObj
    (record : C) (sourceIdent : R.obj record = LocallyFreePolynomialModels.ofBounded A)
    (c : SheafPolynomialEndpointIso a A F) :
    EndpointFiber (markedSourceEndpoint R s M) B :=
  endpointFiberObj (markedSourceEndpoint R s M) B
    (endpointFiberObj (R ⋙ K) M record ((K).mapIso (eqToIso sourceIdent)))
    (eqToIso sourceIdent ≪≫ endpointModeIsoEquiv a A F c)

/-- Both arrows read the original module-sheaf component of the supplied
whole endpoint, after canceling the source identification. -/
theorem boundedMarkedEndpointCarrierIso
    (record : C) (sourceIdent : R.obj record = LocallyFreePolynomialModels.ofBounded A)
    (c : SheafPolynomialEndpointIso a A F) :
    markedEndpointCarrierIso R s M B (boundedMarkedEndpointObj R s record sourceIdent c) = c.onSort s := by
  apply Iso.ext
  change ((K).mapIso (eqToIso sourceIdent)).inv ≫
    ((K).mapIso (eqToIso sourceIdent ≪≫ endpointModeIsoEquiv a A F c)).hom = _
  trans ((K).mapIso (endpointModeIsoEquiv a A F c)).hom
  · simp only [Functor.mapIso_trans, Iso.trans_hom, Iso.inv_hom_id_assoc]
  · exact endpointModeIsoEquiv_hom_onSort a A F c s

variable {P Q k : Type u} [CommRing k]

/-- The actual evaluator at this fixed endpoint computes both original
probe directions on the original record. -/
theorem boundedMarkedEndpointProbeValue
    (record : C) (sourceIdent : R.obj record = LocallyFreePolynomialModels.ofBounded A)
    (c : SheafPolynomialEndpointIso a A F)
    (forward : P → EndpointScalarProbe M (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) M)
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k) :
    ((markedEndpointProbeEvaluation R s M B forward reverse coeff p).obj
      (boundedMarkedEndpointObj R s record sourceIdent c)).as =
      endpointPolynomialProbeValue (c.onSort s) forward reverse coeff p := by
  change endpointPolynomialProbeValue (markedEndpointCarrierIso R s M B
    (boundedMarkedEndpointObj R s record sourceIdent c)) forward reverse coeff p = _
  rw [boundedMarkedEndpointCarrierIso]

/-- Any native test of that same endpoint computes the pullback of the
value on the actual conditional endpoint object. -/
theorem boundedMarkedEndpointNativeProbeValue
    (record : C) (sourceIdent : R.obj record = LocallyFreePolynomialModels.ofBounded A)
    (c : SheafPolynomialEndpointIso a A F)
    (forward : P → EndpointScalarProbe M (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) M)
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    {Y : Scheme.{u}} (g : Y ⟶ X) :
    MvPolynomial.eval₂ (g.appTop.hom.comp coeff) (nativeEndpointProbeValues c s forward reverse g) p =
      g.appTop (((markedEndpointProbeEvaluation R s M B forward reverse coeff p).obj
        (boundedMarkedEndpointObj R s record sourceIdent c)).as) := by
  rw [boundedMarkedEndpointProbeValue R s record sourceIdent c forward reverse coeff p]
  exact nativeEndpointPolynomialProbeValue_eq_pullback c s forward reverse g coeff p

end SHIGURE.ConstrainedChanges
