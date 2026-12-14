import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedEndpointEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Pull the original marked conditional endpoint along the actual scheme map -/

universe u v w

noncomputable section
namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory PolynomialRealizations

variable {C : Type v} [Groupoid.{w} C] {X Y : Scheme.{u}} {S : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  (R : C ⥤ LocallyFreePolynomialModels X S)
  (B : LocallyFreePolynomialModels X S) (s : S.signature.SortType) (M : X.Modules) (g : Y ⟶ X)

local notation "sourceCarrier" => LocallyFreePolynomialModels.carrier (X := X) (T := S) s
local notation "targetCarrier" => LocallyFreePolynomialModels.carrier (X := Y) (T := S) s
local notation "pullModule" => Scheme.Modules.pullback g
local notation "pullModel" => LocallyFreePolynomialModels.pullbackFunctor (T := S) g
local notation "pulledMark" => Functor.obj (pullModule) M
local notation "pulledTarget" => Functor.obj (pullModel) B

/-- Pull the marked carrier along the scheme map while retaining the record for the endpoint
transport in Construction 8.8. -/
private abbrev pullSourceMark :
    EndpointFiber (R ⋙ sourceCarrier) M ⥤ EndpointFiber ((R ⋙ pullModel) ⋙ targetCarrier) pulledMark :=
  endpointFiberMap (𝟭 C) pullModule (Iso.refl _) M pulledMark (Iso.refl _)

local notation "originalEndpoint" => markedSourceEndpoint R s M
local notation "pulledEndpoint" => markedSourceEndpoint (R ⋙ pullModel) s pulledMark

/-- The source marking and the original model endpoint use their actual
module and model coefficient functors respectively. -/
abbrev pullMarkedEndpoint :
    EndpointFiber originalEndpoint B ⥤ EndpointFiber pulledEndpoint pulledTarget :=
  endpointFiberMap (pullSourceMark R s M g) pullModel (Iso.refl _) B pulledTarget (Iso.refl _)

variable {L J k : Type u} [CommRing k]
    (forward : L → EndpointScalarProbe M (B.str.carrier s))
    (reverse : J → EndpointScalarProbe (B.str.carrier s) M)
    (coeff : k →+* Γ(X, ⊤)) (polynomial : MvPolynomial (L ⊕ J) k)

local notation "fullEval" => markedEndpointProbeEvaluation R s M B forward reverse coeff polynomial

/-- The fixed-endpoint evaluator after pulling back its original probes
and coefficient map. -/
abbrev pulledMarkedProbeEvaluation :
    EndpointFiber pulledEndpoint pulledTarget ⥤ Discrete Γ(Y, ⊤) :=
  markedEndpointProbeEvaluation (R ⋙ pullModel) s pulledMark pulledTarget
    (fun i => (forward i).pullback g) (fun j => (reverse j).pullback g)
    (g.appTop.hom.comp coeff) polynomial

/-- The displayed endpoint and its original source marking are pulled
back before the two scalar probes are evaluated. -/
theorem pullMarkedEndpoint_value (x : EndpointFiber originalEndpoint B) :
    ((pulledMarkedProbeEvaluation R B s M g forward reverse coeff polynomial).obj
      ((pullMarkedEndpoint R B s M g).obj x)).as = g.appTop (((fullEval).obj x).as) := by
  have readout :
      markedEndpointCarrierIso (R ⋙ pullModel) s pulledMark pulledTarget ((pullMarkedEndpoint R B s M g).obj x) =
        (pullModule).mapIso (markedEndpointCarrierIso R s M B x) := by
    change (Iso.refl _ ≪≫ (pullModule).mapIso x.fst.iso ≪≫ Iso.refl _).symm ≪≫
        (targetCarrier).mapIso (Iso.refl _ ≪≫ (pullModel).mapIso x.iso ≪≫ Iso.refl _) =
      (pullModule).mapIso (x.fst.iso.symm ≪≫ (sourceCarrier).mapIso x.iso)
    have component :
        (targetCarrier).mapIso ((pullModel).mapIso x.iso) =
          (pullModule).mapIso ((sourceCarrier).mapIso x.iso) :=
      Iso.ext (LocallyFreePolynomialModels.Hom.pullback_onSort g x.iso.hom s)
    simp only [Iso.refl_trans, Iso.trans_refl, Functor.mapIso_trans, Functor.mapIso_symm, component]
  change endpointPolynomialProbeValue
      (markedEndpointCarrierIso (R ⋙ pullModel) s pulledMark pulledTarget ((pullMarkedEndpoint R B s M g).obj x))
      (fun i => (forward i).pullback g) (fun j => (reverse j).pullback g)
      (g.appTop.hom.comp coeff) polynomial = _
  rw [readout]
  exact endpointPolynomialProbeValue_pullback (markedEndpointCarrierIso R s M B x) forward reverse coeff polynomial g

end SHIGURE.ConstrainedChanges
