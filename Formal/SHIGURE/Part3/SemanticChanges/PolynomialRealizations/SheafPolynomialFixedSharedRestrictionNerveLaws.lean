import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Complete nerve comparisons under identity and composite restrictions

## Implementation notes

A strict context equality acts on each chain by the corresponding equality
of functors at all its vertices. The mixed isomorphisms retain their actual
components and need not be transports along equalities.
-/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges

section

variable {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {P : A ⥤ A} {Q : B ⥤ B}
    (p : P = 𝟭 A) (q : Q = 𝟭 B) (χ : P ⋙ F ≅ F ⋙ Q)

/-- The two isomorphisms on the complete nerve for an identity restriction.
Theorem 7.7, API for changeNerveMapIso with the supported restriction
equalities of Construction 7.5. -/
def NerveRestrictId (n : ℕ) : Prop :=
  Functor.isoWhiskerRight (changeNerveMapIso (eqToIso p) n) (changeNerveMap F n) =
    changeNerveMapIso χ n ≪≫
      Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso (eqToIso q) n)

/-- Identity coherence passes from vertices to each complete chain.
Theorem 7.7, API for changeNerveMapIso with the supported restriction
equalities of Construction 7.5. -/
theorem nerveRestrictId_of_components
    (law : ∀ X, F.map (eqToHom (Functor.congr_obj p X)) =
      χ.hom.app X ≫ eqToHom (Functor.congr_obj q (F.obj X))) (n : ℕ) :
    NerveRestrictId F p q χ n := by
  unfold NerveRestrictId
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change F.map ((eqToHom p : P ⟶ 𝟭 A).app (X.of.obj i)) =
    χ.hom.app (X.of.obj i) ≫ (eqToHom q : Q ⟶ 𝟭 B).app (F.obj (X.of.obj i))
  rw [eqToHom_app, eqToHom_app]
  exact law (X.of.obj i)

end

section

variable {A B C D E H : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
  (F : A ⥤ D) (G : B ⥤ E) (L : C ⥤ H)
  (P : A ⥤ B) (Q : B ⥤ C) (R : A ⥤ C)
  (P' : D ⥤ E) (Q' : E ⥤ H) (R' : D ⥤ H)
  (p : P ⋙ Q = R) (q : P' ⋙ Q' = R')
  (x : P ⋙ G ≅ F ⋙ P') (y : Q ⋙ L ≅ G ⋙ Q') (z : R ⋙ L ≅ F ⋙ R')

/-- The two complete comparison routes for a composite context inclusion.
Theorem 7.7, API for changeNerveMapIso with the supported restriction
equalities of Construction 7.5. -/
def NerveRestrictComp (n : ℕ) : Prop :=
  Functor.isoWhiskerRight (changeNerveMapIso (eqToIso p) n) (changeNerveMap L n) ≪≫
      changeNerveMapIso z n =
    Functor.isoWhiskerLeft (changeNerveMap P n) (changeNerveMapIso y n) ≪≫
      Functor.isoWhiskerRight (changeNerveMapIso x n) (changeNerveMap Q' n) ≪≫
      Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso (eqToIso q) n)

/-- The original three mixed comparisons agree on every complete chain
when their pastings agree at each vertex.
Theorem 7.7, API for changeNerveMapIso with the supported restriction
equalities of Construction 7.5. -/
theorem nerveRestrictComp_of_components
    (law : ∀ X, L.map (eqToHom (Functor.congr_obj p X)) ≫ z.hom.app X =
      y.hom.app (P.obj X) ≫ Q'.map (x.hom.app X) ≫ eqToHom (Functor.congr_obj q (F.obj X)))
    (n : ℕ) : NerveRestrictComp F G L P Q R P' Q' R' p q x y z n := by
  unfold NerveRestrictComp
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change L.map ((eqToHom p : P ⋙ Q ⟶ R).app (X.of.obj i)) ≫ z.hom.app (X.of.obj i) =
    y.hom.app (P.obj (X.of.obj i)) ≫ Q'.map (x.hom.app (X.of.obj i)) ≫
      (eqToHom q : P' ⋙ Q' ⟶ R').app (F.obj (X.of.obj i))
  rw [eqToHom_app, eqToHom_app]
  exact law (X.of.obj i)

end

end SHIGURE.PolynomialRealizations.FixedShared
