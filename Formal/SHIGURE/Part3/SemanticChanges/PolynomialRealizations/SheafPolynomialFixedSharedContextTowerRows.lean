import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextVertical

/-! # Composition of coefficient changes along a supported restriction

For Theorem 7.6 the three restriction squares in a tower lie over the same
theory index. Transporting their object equalities along the fiber inclusion
allows both composites to be read in the last fiber.
-/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] {A B C D E H : Jᵒᵖ ⥤ Cat.{v,u}}

local notation "row[" α "," i "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app α (LocallyDiscrete.mk (op i)))

/-- API for the three transports of ContextTowerLaw in Theorem 7.6.
The restriction square on each fiber identifies the total comparison
with a vertical arrow over the original theory index. -/
private theorem contextComparisonOfRows
    (P : A.toPseudoFunctor' ⟶ B.toPseudoFunctor')
    (Q : C.toPseudoFunctor' ⟶ D.toPseudoFunctor')
    (F : A.toPseudoFunctor' ⟶ C.toPseudoFunctor')
    (F' : B.toPseudoFunctor' ⟶ D.toPseudoFunctor')
    (a : CoGrothendieck.map P ⋙ CoGrothendieck.map F' =
      CoGrothendieck.map F ⋙ CoGrothendieck.map Q)
    (s : ∀ i (M : A.obj (op i)), row[F', i].obj (row[P, i].obj M) =
      row[Q, i].obj (row[F, i].obj M))
    (M : TotalCategory A.toPseudoFunctor') :
    (eqToIso a).hom.app M = verticalArrow D M.base (eqToHom (s M.base M.fiber)) :=
  (eqToHom_app a M).trans (verticalArrow_eqToHom D M.base (s M.base M.fiber)).symm

/-- Constructor for ContextTowerLaw in Theorem 7.6. The three squares and
the two vertical compositors are supplied by the chosen interpretations
of Setting 7.1. It suffices to compare the two paths on each fiber. -/
theorem contextTowerLawOfRows
    (P : A.toPseudoFunctor' ⟶ B.toPseudoFunctor')
    (Q : C.toPseudoFunctor' ⟶ D.toPseudoFunctor')
    (R : E.toPseudoFunctor' ⟶ H.toPseudoFunctor')
    (F : A.toPseudoFunctor' ⟶ C.toPseudoFunctor')
    (G : C.toPseudoFunctor' ⟶ E.toPseudoFunctor')
    (K : A.toPseudoFunctor' ⟶ E.toPseudoFunctor')
    (F' : B.toPseudoFunctor' ⟶ D.toPseudoFunctor')
    (G' : D.toPseudoFunctor' ⟶ H.toPseudoFunctor')
    (K' : B.toPseudoFunctor' ⟶ H.toPseudoFunctor')
    (a : CoGrothendieck.map P ⋙ CoGrothendieck.map F' =
      CoGrothendieck.map F ⋙ CoGrothendieck.map Q)
    (b : CoGrothendieck.map Q ⋙ CoGrothendieck.map G' =
      CoGrothendieck.map G ⋙ CoGrothendieck.map R)
    (c : CoGrothendieck.map P ⋙ CoGrothendieck.map K' =
      CoGrothendieck.map K ⋙ CoGrothendieck.map R)
    (X : CoGrothendieck.map F ⋙ CoGrothendieck.map G ≅ CoGrothendieck.map K)
    (Y : CoGrothendieck.map F' ⋙ CoGrothendieck.map G' ≅ CoGrothendieck.map K')
    (x : ∀ i (M : A.obj (op i)), row[G, i].obj (row[F, i].obj M) ⟶ row[K, i].obj M)
    (y : ∀ i (N : B.obj (op i)), row[G', i].obj (row[F', i].obj N) ⟶ row[K', i].obj N)
    (s : ∀ i (M : A.obj (op i)), row[F', i].obj (row[P, i].obj M) =
      row[Q, i].obj (row[F, i].obj M))
    (t : ∀ i (N : C.obj (op i)), row[G', i].obj (row[Q, i].obj N) =
      row[R, i].obj (row[G, i].obj N))
    (w : ∀ i (M : A.obj (op i)), row[K', i].obj (row[P, i].obj M) =
      row[R, i].obj (row[K, i].obj M))
    (hx : ∀ M, X.hom.app M = verticalArrow E M.base (x M.base M.fiber))
    (hy : ∀ N, Y.hom.app N = verticalArrow H N.base (y N.base N.fiber))
    (square : ∀ i M, y i (row[P, i].obj M) ≫ eqToHom (w i M) =
      row[G', i].map (eqToHom (s i M)) ≫ eqToHom (t i (row[F, i].obj M)) ≫
        row[R, i].map (x i M)) :
    ContextTowerLaw (CoGrothendieck.map P) (CoGrothendieck.map Q)
      (CoGrothendieck.map R) (eqToIso a) (eqToIso b) (eqToIso c) X Y := by
  intro M
  rw [hx, hy,
    contextComparisonOfRows (A := A) (B := B) (C := C) (D := D) P Q F F' a s,
    contextComparisonOfRows (A := C) (B := D) (C := E) (D := H) Q R G G' b t,
    contextComparisonOfRows (A := A) (B := B) (C := E) (D := H) P R K K' c w,
    map_verticalArrow (F := D) (G := H), map_verticalArrow (F := E) (G := H)]
  erw [verticalArrow_comp, verticalArrow_comp, verticalArrow_comp]
  exact congrArg (verticalArrow H M.base) (square M.base M.fiber)

end SHIGURE.PolynomialRealizations.FixedShared
