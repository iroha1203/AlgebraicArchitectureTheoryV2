import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback

/-! # The original endpoint descent equivalence, in both directions

The local reader is actual scheme pullback followed by the two inverse C2
counits. It generates no new preservation certificate: both operations are
existing main APIs on the original endpoint data and all its primitive graphs.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations

/-- Naturality is computed with all four natural isomorphisms abstract,
while its result uses their pointwise composition isomorphisms. This keeps
application of a composite natural isomorphism out of the scheme specialization. -/
private theorem polynomialCandidateIsoTransition_comm
    {C D : Type*} [Category* C] [Category* D]
    (F G Q P R : C ⥤ D)
    (e : F ≅ P) (e' : P ≅ Q) (d : G ≅ R) (d' : R ≅ Q)
    {M N : C} (H : M ⟶ N) :
    F.map H ≫ ((e.app N ≪≫ e'.app N).hom ≫ (d.app N ≪≫ d'.app N).inv) =
      ((e.app M ≪≫ e'.app M).hom ≫ (d.app M ≪≫ d'.app M).inv) ≫ G.map H := by
  exact ((e ≪≫ e') ≪≫ (d ≪≫ d').symm).hom.naturality H

/-- Naturality of the original scheme-module composition comparisons makes
any global module map compatible with the actual canonical cover transitions. -/
private theorem polynomialCandidateCanonicalMap_comm {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (H : M ⟶ N)
    (q : Y ⟶ X) {r l : cover.I₀} (p : Y ⟶ cover.X r) (t : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (ht : t ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map ((Scheme.Modules.pullback (cover.f r)).map H) ≫
        RealizationFamilies.canonicalModuleTransition cover N hN q p t hp ht =
      RealizationFamilies.canonicalModuleTransition cover M hM q p t hp ht ≫
        (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback (cover.f l)).map H) := by
  rw [RealizationFamilies.canonicalModuleTransition_eq_composition,
    RealizationFamilies.canonicalModuleTransition_eq_composition]
  exact polynomialCandidateIsoTransition_comm
    (Scheme.Modules.pullback (cover.f r) ⋙ Scheme.Modules.pullback p)
    (Scheme.Modules.pullback (cover.f l) ⋙ Scheme.Modules.pullback t)
    (Scheme.Modules.pullback q)
    (Scheme.Modules.pullback (p ≫ cover.f r))
    (Scheme.Modules.pullback (t ≫ cover.f l))
    (Scheme.Modules.pullbackComp p (cover.f r)) (Scheme.Modules.pullbackCongr hp)
    (Scheme.Modules.pullbackComp t (cover.f l)) (Scheme.Modules.pullbackCongr ht) H

section EndpointDescent
variable {sigS sigT : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  {IS IT : Type u} (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (a : Interpretation (equationTheory ES) (equationTheory ET))

local notation "A₀" => polynomialDescendedModel ES m dA cover DS
local notation "B₀" => polynomialDescendedModel ET n dB cover DT

/-- Read a global original endpoint on each original local model using actual pullback and the same two original inverse counits. -/
def polynomialCandidateRestrictEndpoint (c : SheafPolynomialEndpointIso a A₀ B₀) (r : cover.I₀) :
    SheafPolynomialEndpointIso a (DS.obj r) (DT.obj r) :=
  SheafPolynomialEndpointIso.conjugateByModelIso
    (polynomialDescendedLocalModelIso ES m dA cover DS r).symm
    (polynomialDescendedLocalModelIso ET n dB cover DT r).symm (c.pullback (cover.f r))

/-- Normalizing the actual original local reader recovers the original whole pulled endpoint, including its inverse and graphs. -/
theorem polynomialCandidateNormalized_restrictEndpoint (c : SheafPolynomialEndpointIso a A₀ B₀) (r : cover.I₀) :
    polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a
        (polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a c) r = c.pullback (cover.f r) := by
  simpa only [polynomialCandidateNormalizedEndpoint_eq_conjugate, polynomialCandidateRestrictEndpoint,
    Iso.symm_symm_eq] using
    SheafPolynomialEndpointIso.conjugateByModelIso_symm
      (polynomialDescendedLocalModelIso ES m dA cover DS r).symm
      (polynomialDescendedLocalModelIso ET n dB cover DT r).symm (c.pullback (cover.f r))

/-- The actual reader satisfies the original ordinary transition condition, generated from the canonical global map and the original two C2 counit squares. -/
theorem polynomialCandidateRestrictEndpoint_compatible (c : SheafPolynomialEndpointIso a A₀ B₀) :
    PolynomialMixedCompatible ES ET m n dA dB cover DS DT a
      (fun r => (polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a c r).toChange) := by
  intro s Y q r l p t hp ht
  let er := (Scheme.Modules.pullback p).mapIso (polynomialDescendedLocalCarrierIso ES m dA cover DS r s)
  let el := (Scheme.Modules.pullback t).mapIso (polynomialDescendedLocalCarrierIso ES m dA cover DS l s)
  let fr := (Scheme.Modules.pullback p).mapIso (polynomialDescendedLocalCarrierIso ET n dB cover DT r (a.onSort s))
  let fl := (Scheme.Modules.pullback t).mapIso (polynomialDescendedLocalCarrierIso ET n dB cover DT l (a.onSort s))
  let source := ((polynomialCarrierDescentData (equationTheory ES) m dA cover DS s).hom q p t hp ht).hom
  let target := ((polynomialCarrierDescentData (equationTheory ET) n dB cover DT (a.onSort s)).hom q p t hp ht).hom
  let sourceCanonical := RealizationFamilies.canonicalModuleTransition cover
    ((A₀).str.carrier s) ((A₀).carrierRank s).1.quasiCoherent q p t hp ht
  let targetCanonical := RealizationFamilies.canonicalModuleTransition cover
    ((B₀).str.carrier (a.onSort s)) ((B₀).carrierRank (a.onSort s)).1.quasiCoherent q p t hp ht
  have sourceComm : er.hom ≫ source = sourceCanonical ≫ el.hom := by
    simpa only [er, el, source, sourceCanonical, Functor.mapIso_hom] using
      polynomialMixedCounit_comm ES m dA cover DS q p t hp ht s
  have targetComm : fr.hom ≫ target = targetCanonical ≫ fl.hom := by
    simpa only [fr, fl, target, targetCanonical, Functor.mapIso_hom] using
      polynomialMixedCounit_comm ET n dB cover DT q p t hp ht (a.onSort s)
  have sourceInverse : er.inv ≫ sourceCanonical = source ≫ el.inv := by
    apply er.inv_comp_eq.mpr
    simpa only [Category.assoc] using (el.comp_inv_eq.mpr sourceComm).symm
  have targetInverse : fr.inv ≫ targetCanonical = target ≫ fl.inv := by
    apply fr.inv_comp_eq.mpr
    simpa only [Category.assoc] using (fl.comp_inv_eq.mpr targetComm).symm
  have canonical := polynomialCandidateCanonicalMap_comm cover ((A₀).str.carrier s)
    ((B₀).str.carrier (a.onSort s)) ((A₀).carrierRank s).1.quasiCoherent
    ((B₀).carrierRank (a.onSort s)).1.quasiCoherent (c.onSort s).hom q p t hp ht
  have original := conjugateArrow_comm er.symm fr.symm el.symm fl.symm
    source target sourceCanonical targetCanonical sourceInverse targetInverse
    ((Scheme.Modules.pullback p).map ((Scheme.Modules.pullback (cover.f r)).map (c.onSort s).hom))
    ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullback (cover.f l)).map (c.onSort s).hom)) canonical
  simp only [polynomialCandidateRestrictEndpoint, SheafPolynomialEndpointIso.conjugateByModelIso_toChange,
    SheafPolynomialChange.conjugateByModelIso_onSort, SheafPolynomialEndpointIso.pullback_toChange,
    SheafPolynomialChange.pullback_onSort, Functor.map_comp]
  simpa only [er, el, fr, fl, Functor.mapIso_hom, Functor.mapIso_inv] using original

/-- Exactly the original compatible local endpoint families; no global effectivity or chosen comparison is part of this type. -/
abbrev PolynomialCandidateLocalEndpoint :=
  {C : ∀ r, SheafPolynomialEndpointIso a (DS.obj r) (DT.obj r) //
    PolynomialMixedCompatible ES ET m n dA dB cover DS DT a (fun r => (C r).toChange)}

/-- The reader of a glued original local family is that entire original family. -/
theorem polynomialCandidateRestrict_descendedEndpoint
    (C : PolynomialCandidateLocalEndpoint ES ET m n dA dB cover DS DT a) :
    polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a
      (polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C.val C.property) = C.val := by
  funext r
  have pulled :
      (polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C.val C.property).pullback (cover.f r) =
        polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C.val r := by
    apply SheafPolynomialEndpointIso.ext
    funext s
    exact polynomialCandidateDescendedEndpoint_recovers ES ET m n dA dB cover DS DT a C.val C.property r s
  unfold polynomialCandidateRestrictEndpoint
  rw [pulled]
  exact SheafPolynomialEndpointIso.conjugateByModelIso_symm
    (polynomialDescendedLocalModelIso ES m dA cover DS r)
    (polynomialDescendedLocalModelIso ET n dB cover DT r) (C.val r)

/-- Gluing the actual local reader returns the original independent global endpoint, without reconstructing labels from the cover. -/
theorem polynomialCandidateDescended_restrictEndpoint (c : SheafPolynomialEndpointIso a A₀ B₀) :
    polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a
      (polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a c)
      (polynomialCandidateRestrictEndpoint_compatible ES ET m n dA dB cover DS DT a c) = c := by
  symm
  apply polynomialCandidateDescendedEndpoint_unique ES ET m n dA dB cover DS DT a
    (polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a c)
    (polynomialCandidateRestrictEndpoint_compatible ES ET m n dA dB cover DS DT a c)
  intro r s
  exact congrArg (fun e : SheafPolynomialEndpointIso a ((A₀).pullback (cover.f r))
      ((B₀).pullback (cover.f r)) => e.onSort s)
    (polynomialCandidateNormalized_restrictEndpoint ES ET m n dA dB cover DS DT a c r).symm

/-- The same original local/global endpoint Hom has both actual pullback/conjugation and original C2 glue as inverse functions. -/
def polynomialCandidateEndpointDescentEquiv :
    PolynomialCandidateLocalEndpoint ES ET m n dA dB cover DS DT a ≃ SheafPolynomialEndpointIso a A₀ B₀ where
  toFun C := polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C.val C.property
  invFun c := ⟨polynomialCandidateRestrictEndpoint ES ET m n dA dB cover DS DT a c,
    polynomialCandidateRestrictEndpoint_compatible ES ET m n dA dB cover DS DT a c⟩
  left_inv C := Subtype.ext (polynomialCandidateRestrict_descendedEndpoint ES ET m n dA dB cover DS DT a C)
  right_inv c := polynomialCandidateDescended_restrictEndpoint ES ET m n dA dB cover DS DT a c

end EndpointDescent
end SHIGURE.ConstrainedChanges
