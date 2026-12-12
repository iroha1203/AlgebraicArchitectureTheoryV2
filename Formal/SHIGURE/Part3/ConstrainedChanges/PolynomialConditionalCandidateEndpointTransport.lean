import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Naturality of the candidate fixed-endpoint comparison

## Implementation notes

Construct the endpoint cell on the original comparison before
lifting it to the evaluated fiber, so that the prescribed endpoint
identification remains visible on both paths.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {P P' C C' M M' : Type*}
  [Groupoid P] [Groupoid P'] [Groupoid C] [Groupoid C'] [Category M] [Category M']
  (e : P ≌ C) (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C') (B : M ⥤ M')
  (F : C ⥤ M) (F' : C' ⥤ M')
  (comparison : K ⋙ e'.functor ≅ e.functor ⋙ L) (endpoint : L ⋙ F' ≅ F ⋙ B)

/-- The candidate transport uses the given original comparison square and
the given original endpoint transport at the evaluated record. -/
def candidateEndpointTransportCell :
    K ⋙ (e'.functor ⋙ F') ≅ (e.functor ⋙ F) ⋙ B :=
  NatIso.ofComponents
    (fun x => F'.mapIso (comparison.app x) ≪≫ endpoint.app (e.functor.obj x)) (by
      intro x y f
      change F'.map (e'.functor.map (K.map f)) ≫
          (F'.map (comparison.hom.app y) ≫ endpoint.hom.app (e.functor.obj y)) =
        (F'.map (comparison.hom.app x) ≫ endpoint.hom.app (e.functor.obj x)) ≫
          B.map (F.map (e.functor.map f))
      have comparisonNatural : e'.functor.map (K.map f) ≫ comparison.hom.app y =
          comparison.hom.app x ≫ L.map (e.functor.map f) := comparison.hom.naturality f
      have endpointNatural : F'.map (L.map (e.functor.map f)) ≫ endpoint.hom.app (e.functor.obj y) =
          endpoint.hom.app (e.functor.obj x) ≫ B.map (F.map (e.functor.map f)) :=
        endpoint.hom.naturality (e.functor.map f)
      rw [← F'.map_comp_assoc, comparisonNatural, F'.map_comp_assoc, Category.assoc]
      exact congrArg (fun g => F'.map (comparison.hom.app x) ≫ g) endpointNatural)

variable (a : M) (a' : M') (δ : B.obj a ≅ a')

/-- Taking the actual candidate-to-original comparison commutes with
fixed-endpoint transport. Its original-record component is the given
candidate comparison and its fixed witness component is the identity. -/
def candidateEndpointComparison_transport :
    endpointFiberMap K B (candidateEndpointTransportCell e e' K L B F F' comparison endpoint) a a' δ ⋙
        candidateEndpointComparison e' F' a' ≅
      candidateEndpointComparison e F a ⋙ endpointFiberMap L B endpoint a a' δ :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (comparison.app x.fst) (Iso.refl _) (by
      change F'.map (comparison.app x.fst).hom ≫
          (endpoint.app (e.functor.obj x.fst) ≪≫ B.mapIso x.iso ≪≫ δ).hom =
        ((F'.mapIso (comparison.app x.fst) ≪≫ endpoint.app (e.functor.obj x.fst)) ≪≫
          B.mapIso x.iso ≪≫ δ).hom ≫ 𝟙 _
      simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Category.comp_id])) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact comparison.hom.naturality f.fst
      · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
