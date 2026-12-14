import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRelativeEndpointReadout

/-! # Naturality of the relative endpoint readout -/

universe u v w hu hv hw

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Groupoid.{hu} C] {D : Type v} [Category.{hv} D]
  {A : Type w} [Category.{hw} A]
  (R : C ⥤ D) (K : D ⥤ A) (M : A)

variable (B : D)

/-- Cancel the preserved source mark and use the endpoint triangle to prove invariance of the
relative probe in Construction 8.8. -/
private theorem relativeIso_eq {U V : A} (comparison : U ⟶ V)
    (source : U ≅ M) (nextSource : V ≅ M) (target : U ≅ K.obj B) (nextTarget : V ≅ K.obj B)
    (mark : comparison ≫ nextSource.hom = source.hom)
    (endpoint : comparison ≫ nextTarget.hom = target.hom) :
    source.symm ≪≫ target = nextSource.symm ≪≫ nextTarget := by
  have markedComparison : source.inv ≫ comparison = nextSource.inv := by
    apply (cancel_mono nextSource.hom).1
    simp only [Category.assoc, mark, Iso.inv_hom_id]
  apply Iso.ext
  change source.inv ≫ target.hom = nextSource.inv ≫ nextTarget.hom
  rw [← endpoint, ← Category.assoc, markedComparison]

/-- The comparison equation at each marking preserves the entire relative
isomorphism, so a readout of either of its arrows is invariant. -/
theorem relativeEndpointIso_eq {x y : EndpointFiber (markedEndpointReadout R K M) B} (f : x ⟶ y) :
    relativeEndpointIso R K M B x = relativeEndpointIso R K M B y := by
  have mark := endpointFiber_hom_condition (R ⋙ K) M f.fst
  have endpoint := congrArg K.map (endpointFiber_hom_condition (markedEndpointReadout R K M) B f)
  rw [Functor.map_comp] at endpoint
  exact relativeIso_eq K M B (K.map (R.map f.fst.fst))
    x.fst.iso y.fst.iso (K.mapIso x.iso) (K.mapIso y.iso) mark endpoint

/-- Read any value of the two given identifications. The actual
comparison equations identify the entire argument of the readout. -/
def relativeEndpointEvaluation {E : Type*} (value : (M ≅ K.obj B) → E) :
    EndpointFiber (markedEndpointReadout R K M) B ⥤ Discrete E where
  obj x := Discrete.mk (value (relativeEndpointIso R K M B x))
  map f := eqToHom (congrArg (fun j => Discrete.mk (value j)) (relativeEndpointIso_eq R K M B f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end SHIGURE.ConstrainedChanges
