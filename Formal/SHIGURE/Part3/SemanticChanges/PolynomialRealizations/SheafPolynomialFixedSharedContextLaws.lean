import Mathlib.CategoryTheory.EqToHom

/-! # Coefficient compatibility of a supported restriction (Theorems 7.6–7.7)

## Implementation notes

Use the original functors as parameters at both ends of the passage from
a row to the total category and then to the fixed fiber. This avoids
comparing the expanded total objects when applying the same equation.
The laws are equations of arrows, including the transport of the functor
square and the actual units and compositors of Setting 7.1.
-/

namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory

/-- Unit condition for Theorem 7.6. The two units come from the coefficient
action of Setting 7.1 and the comparison from the supported restriction. -/
def ContextUnitLaw {A B : Type*} [Category* A] [Category* B]
    (L : A ⥤ B) {F : A ⥤ A} {G : B ⥤ B} (k : L ⋙ G ≅ F ⋙ L)
    (X : F ≅ 𝟭 A) (Y : G ≅ 𝟭 B) : Prop :=
  ∀ M, k.hom.app M ≫ L.map (X.hom.app M) = Y.hom.app (L.obj M)

/-- Composition condition for Theorem 7.6. Use all three restriction squares
and both coefficient compositors of Setting 7.1, in pullback order. -/
def ContextTowerLaw {A B C D E H : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    (P : A ⥤ B) (Q : C ⥤ D) (R : E ⥤ H)
    {F : A ⥤ C} {G : C ⥤ E} {K : A ⥤ E}
    {F' : B ⥤ D} {G' : D ⥤ H} {K' : B ⥤ H}
    (a : P ⋙ F' ≅ F ⋙ Q) (b : Q ⋙ G' ≅ G ⋙ R) (c : P ⋙ K' ≅ K ⋙ R)
    (x : F ⋙ G ≅ K) (y : F' ⋙ G' ≅ K') : Prop :=
  ∀ M, y.hom.app (P.obj M) ≫ c.hom.app M =
    G'.map (a.hom.app M) ≫ b.hom.app (F.obj M) ≫ R.map (x.hom.app M)

end SHIGURE.PolynomialRealizations.FixedShared
