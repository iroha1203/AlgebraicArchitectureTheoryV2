import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Lifting a syntax diagram to the fixed endpoint in Corollary 8.9

## Implementation notes

Keep the chosen syntax diagram `X` and transport the identification of `R`
along the given comparison `h`. Choosing a new inverse image under `e`
would lose the prescribed syntax objects and comparison arrows.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Category A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) (F : C ⥤ M) (b : M) (R : A ⥤ EndpointFiber F b) (X : A ⥤ P)
  (h : X ⋙ e.functor ≅ R ⋙ CategoricalPullback.π₁ _ _)

/-- Corollary 8.9 API for a syntax diagram whose evaluation under the
equivalence of Theorem 8.6 is identified with the underlying records of `R`.
The endpoint equation follows from naturality of that identification. -/
def liftSyntaxEndpoint : A ⥤ EndpointFiber (e.functor ⋙ F) b where
  obj x := endpointFiberObj (e.functor ⋙ F) b (X.obj x)
    (F.mapIso (h.app x) ≪≫ (R.obj x).iso)
  map {x y} f := endpointFiberHom (e.functor ⋙ F) b (X.map f) (by
    have hn : e.functor.map (X.map f) ≫ h.hom.app y =
        h.hom.app x ≫ (R.map f).fst := h.hom.naturality f
    change F.map (e.functor.map (X.map f)) ≫
        (F.map (h.hom.app y) ≫ (R.obj y).iso.hom) =
      F.map (h.hom.app x) ≫ (R.obj x).iso.hom
    rw [← F.map_comp_assoc, hn, F.map_comp_assoc, endpointFiber_hom_condition F b (R.map f)])
  map_id x := CategoricalPullback.hom_ext (X.map_id x) (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext (X.map_comp f g) (Subsingleton.elim _ _)

/-- Evaluating `liftSyntaxEndpoint` recovers the specified fixed-endpoint
diagram of Corollary 8.9 with the given comparison on underlying records. -/
def liftSyntaxEndpointComparison :
    liftSyntaxEndpoint e F b R X h ⋙ candidateEndpointComparison e F b ≅ R :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (h.app x) (eqToIso (Subsingleton.elim _ _))
      (by exact (Category.comp_id _).symm)) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · exact h.hom.naturality f
    · apply Subsingleton.elim)

/-- The record component of the comparison in Corollary 8.9 is exactly
the original syntax comparison, including its action on automorphisms. -/
theorem liftSyntaxEndpointComparison_hom_app_fst (x : A) :
    ((liftSyntaxEndpointComparison e F b R X h).hom.app x).fst = h.hom.app x := rfl

end SHIGURE.ConstrainedChanges
