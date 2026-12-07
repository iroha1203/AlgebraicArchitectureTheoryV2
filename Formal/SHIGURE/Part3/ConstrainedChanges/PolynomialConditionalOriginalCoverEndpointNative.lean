import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointNormalization

/-! # Whole native comparison on the original fppf cover -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U) (τ : equationTheory E ≅ U)
  (hτ : Theory.ofInterpretation a = τ.hom)

local notation "A" => polynomialDescendedModel E rank d cover D

/-- An identity in a composite of isomorphisms can be removed before evaluating it in a concrete category. -/
private theorem compose_iso_refl {C : Type*} [Category C] {P Q R : C}
    (x : P ≅ Q) (y : Q ≅ R) :
    x ≪≫ Iso.refl Q ≪≫ y = x ≪≫ y :=
  congrArg (fun z : Q ≅ R => x ≪≫ z) (Iso.refl_trans y)

/-- Transport the original local native identification by the original source
counit, the prescribed target's test comparison, and the actual quotient arrow. -/
def originalCoverLocalNativeEndpoint (r : cover.I₀)
    (l : SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (A).toModel Y (g ≫ cover.f r) ≅ (Theory.modelPullback τ.hom).obj (F.toModel Y (g ≫ cover.f r)) :=
  polynomialMixedLocalTestIso E rank d cover D r Y g ≪≫ l.toNativeModelIso Y g ≪≫
    a.pullback.mapIso (F.pullbackTestModelIso (cover.f r) Y g) ≪≫
    eqToIso (polynomialRepresentativeModelEq τ.hom a hτ (F.toModel Y (g ≫ cover.f r)))

/-- The descended comparison recovers the complete original native
isomorphism on every further test of each original cover member.

This is the original-cover readout used for Corollary 8.9. The input recovery equation is provided by effective descent and the theory equality identifies the chosen interpretation with the native isomorphism. -/
theorem originalCoverEndpoint_native_recovers
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (c : SheafPolynomialEndpointIso a A F)
    (recovery : ∀ r, c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r)
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    c.toTheoryNativeIso τ.hom hτ Y (g ≫ cover.f r) =
      originalCoverLocalNativeEndpoint E rank d cover D F a τ hτ r (L r) Y g := by
  have components (s : sig.SortType) : (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
      (polynomialNormalizedFixedEndpoint E rank d cover D F a L r).onSort s :=
    (SheafPolynomialEndpointIso.pullback_onSort (cover.f r) c s).symm.trans
      (congrArg (fun o : SheafPolynomialEndpointIso a
        ((A).pullback (cover.f r)) (F.pullback (cover.f r)) => o.onSort s) (recovery r))
  rw [SheafPolynomialEndpointIso.theoryNativeIso_recovery c (cover.f r)
    (polynomialNormalizedFixedEndpoint E rank d cover D F a L r) components τ.hom hτ Y g]
  simp only [SheafPolynomialEndpointIso.transportedNativeIso, polynomialNormalizedFixedEndpoint,
    conjugateFixedEndpointSource, SheafPolynomialEndpointIso.conjugateByModelIso_native,
    Functor.mapIso_refl, Iso.refl_symm, originalCoverLocalNativeEndpoint,
    polynomialMixedLocalTestIso, Iso.trans_assoc]
  let test := (A).pullbackTestModelIso (cover.f r) Y g
  let counit := (sheafPolynomialEvaluation Y g).mapIso (polynomialDescendedLocalModelIso E rank d cover D r)
  let tail := a.pullback.mapIso (F.pullbackTestModelIso (cover.f r) Y g) ≪≫
    eqToIso (polynomialRepresentativeModelEq τ.hom a hτ (F.toModel Y (g ≫ cover.f r)))
  exact congrArg (fun z : (D.obj r).toModel Y g ≅
      (Theory.modelPullback τ.hom).obj (F.toModel Y (g ≫ cover.f r)) => test.symm ≪≫ counit ≪≫ z)
    (compose_iso_refl ((L r).toNativeModelIso Y g) tail)

end SHIGURE.PolynomialRealizations
