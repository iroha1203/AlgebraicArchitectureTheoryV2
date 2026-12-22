import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelAssociativity

/-! # Coherence of the actual affine coefficient comparisons

## Implementation notes

First read the Part 3 comparison isomorphisms on each underlying
sheaf, where the original module pullback laws apply. Then use the two
unit squares and the three-change comparison of the projective tables.
The comparison on the affine tables includes both the change of
coefficient rings and the intervening choices of presentations.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

namespace NativePullback

open LocallyFreePolynomialModels

variable {W X Y Z : Scheme.{u}}

/-- Each primitive-preserving comparison is pulled back by the module
functor of the actual test morphism. -/
private theorem map_onSort (f : Y ⟶ X) {A B : LocallyFreePolynomialModels X T}
    (H : A ⟶ B) (s : T.signature.SortType) :
    ((pullbackFunctor f).map H).onSort s = (Scheme.Modules.pullback f).map (H.onSort s) :=
  rfl

/-- The left unit law for the full Part 3 comparison. -/
theorem id_left (f : Y ⟶ X) :
    pullbackComp (T := T) (𝟙 X) f =
      Functor.isoWhiskerRight (pullbackId X) (pullbackFunctor f) ≪≫
        Functor.leftUnitor _ := by
  apply Iso.ext
  symm
  rw [← Iso.inv_comp_eq_id]
  apply NatTrans.ext
  funext A
  apply Hom.ext
  funext s
  have law := congrArg (fun η => η.app (A.str.carrier s))
    (Scheme.Modules.pseudofunctor_left_unitality f)
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, eqToHom_app, eqToHom_refl, NatTrans.id_app, comp_onSort,
    map_onSort, pullbackComp_inv_onSort, pullbackId_hom_onSort, id_onSort, Category.comp_id] using law

/-- The right unit law for the full Part 3 comparison. -/
theorem id_right (f : Y ⟶ X) :
    pullbackComp (T := T) f (𝟙 Y) =
      Functor.isoWhiskerLeft (pullbackFunctor f) (pullbackId Y) ≪≫
        Functor.rightUnitor _ := by
  apply Iso.ext
  symm
  rw [← Iso.inv_comp_eq_id]
  apply NatTrans.ext
  funext A
  apply Hom.ext
  funext s
  have law := congrArg (fun η => η.app (A.str.carrier s))
    (Scheme.Modules.pseudofunctor_right_unitality f)
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, eqToHom_app, eqToHom_refl, NatTrans.id_app, comp_onSort,
    pullbackComp_inv_onSort, pullbackId_hom_onSort, id_onSort, Category.comp_id] using law

/-- The associative law for the Part 3 pullback compositors on all schemes. -/
theorem assoc (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    Functor.isoWhiskerRight (pullbackComp (T := T) f g) (pullbackFunctor h) ≪≫
        pullbackComp (g ≫ f) h =
      Functor.associator (pullbackFunctor f) (pullbackFunctor g) (pullbackFunctor h) ≪≫
        Functor.isoWhiskerLeft (pullbackFunctor f) (pullbackComp g h) ≪≫
          pullbackComp f (h ≫ g) := by
  apply Iso.ext
  symm
  rw [← Iso.inv_comp_eq_id]
  apply NatTrans.ext
  funext A
  apply Hom.ext
  funext s
  have law := congrArg (fun η => η.app (A.str.carrier s))
    (Scheme.Modules.pseudofunctor_associativity h g f)
  simpa only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, comp_onSort, map_onSort, pullbackComp_inv_onSort,
    pullbackComp_hom_onSort, id_onSort, Category.assoc, Category.id_comp] using law

end NativePullback

namespace ModelTable

variable {R S U L : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing L]

/-- Apply the original unit before an arbitrary change of affine coefficients. -/
theorem pullbackComp_id_left (f : Spec (.of S) ⟶ Spec (.of R)) :
    pullbackComp T (𝟙 (Spec (.of R))) f =
      Functor.isoWhiskerRight (pullbackId R T) (pullback T f) ≪≫ Functor.leftUnitor _ := by
  change transferComp (LocallyFreePolynomialModels.pullbackFunctor (T := T)
      (𝟙 (Spec (.of R)))) (LocallyFreePolynomialModels.pullbackFunctor f) ≪≫
    transferIso (LocallyFreePolynomialModels.pullbackComp (𝟙 (Spec (.of R))) f) = _
  rw [NativePullback.id_left]
  exact transferCompIso_id_left (LocallyFreePolynomialModels.pullbackId _)
    (LocallyFreePolynomialModels.pullbackFunctor f)

/-- The corresponding unit at the destination of the coefficient change. -/
theorem pullbackComp_id_right (f : Spec (.of S) ⟶ Spec (.of R)) :
    pullbackComp T f (𝟙 (Spec (.of S))) =
      Functor.isoWhiskerLeft (pullback T f) (pullbackId S T) ≪≫ Functor.rightUnitor _ := by
  change transferComp (LocallyFreePolynomialModels.pullbackFunctor (T := T) f)
    (LocallyFreePolynomialModels.pullbackFunctor (𝟙 (Spec (.of S)))) ≪≫
    transferIso (LocallyFreePolynomialModels.pullbackComp f (𝟙 (Spec (.of S)))) = _
  rw [NativePullback.id_right]
  exact transferCompIso_id_right (LocallyFreePolynomialModels.pullbackFunctor f)
    (LocallyFreePolynomialModels.pullbackId _)

/-- Theorem 22.2a(3). For any three affine coefficient changes the two
composites of the specified local comparison isomorphisms agree. -/
theorem pullbackComp_assoc (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of U) ⟶ Spec (.of S)) (h : Spec (.of L) ⟶ Spec (.of U)) :
    Functor.isoWhiskerRight (pullbackComp T f g) (pullback T h) ≪≫ pullbackComp T (g ≫ f) h =
      Functor.associator (pullback T f) (pullback T g) (pullback T h) ≪≫
        Functor.isoWhiskerLeft (pullback T f) (pullbackComp T g h) ≪≫
          pullbackComp T f (h ≫ g) :=
  transferCompIso_assoc (LocallyFreePolynomialModels.pullbackFunctor f)
    (LocallyFreePolynomialModels.pullbackFunctor g) (LocallyFreePolynomialModels.pullbackFunctor h)
    (LocallyFreePolynomialModels.pullbackComp f g) (LocallyFreePolynomialModels.pullbackComp g h)
    (LocallyFreePolynomialModels.pullbackComp (g ≫ f) h)
    (LocallyFreePolynomialModels.pullbackComp f (h ≫ g)) (NativePullback.assoc f g h)

end ModelTable

end

end SHIGURE.Reconstruction.ProjectiveTests
