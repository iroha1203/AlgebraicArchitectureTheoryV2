import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextVertical

/-! # Lift the unit equation before instantiating the model categories

The total and fiberwise routes in Theorem 7.6 share one restriction and
two coefficient functors. All endpoints below come from those three maps.
-/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] {A B : Jᵒᵖ ⥤ Cat.{v,u}}

local notation "row[" α "," i "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app α (LocallyDiscrete.mk (op i)))

/-- Theorem 7.6 unit criterion. For a commuting restriction square with vertical coefficient units,
lift the fiberwise unit equation through the original index inclusion. -/
theorem contextUnitLawOfRows
    (L : A.toPseudoFunctor' ⟶ B.toPseudoFunctor')
    (F : A.toPseudoFunctor' ⟶ A.toPseudoFunctor')
    (G : B.toPseudoFunctor' ⟶ B.toPseudoFunctor')
    (k : CoGrothendieck.map L ⋙ CoGrothendieck.map G =
      CoGrothendieck.map F ⋙ CoGrothendieck.map L)
    (X : CoGrothendieck.map F ≅ 𝟭 _) (Y : CoGrothendieck.map G ≅ 𝟭 _)
    (x : ∀ i (M : A.obj (op i)), row[F, i].obj M ⟶ M)
    (y : ∀ i (N : B.obj (op i)), row[G, i].obj N ⟶ N)
    (s : ∀ i (M : A.obj (op i)), row[G, i].obj (row[L, i].obj M) =
      row[L, i].obj (row[F, i].obj M))
    (hx : ∀ M, X.hom.app M = verticalArrow A M.base (x M.base M.fiber))
    (hy : ∀ N, Y.hom.app N = verticalArrow B N.base (y N.base N.fiber))
    (square : ∀ i M, eqToHom (s i M) ≫ row[L, i].map (x i M) =
      y i (row[L, i].obj M)) :
    ContextUnitLaw (CoGrothendieck.map L) (eqToIso k) X Y := by
  intro M
  rw [eqToIso.hom, eqToHom_app, hx, hy, map_verticalArrow (F := A) (G := B)]
  have lift := verticalArrow_eqToHom B M.base (s M.base M.fiber)
  change eqToHom (congrArg (fun N => (⟨M.base, N⟩ : TotalCategory B.toPseudoFunctor'))
    (s M.base M.fiber)) ≫ _ = _
  rw [← lift, verticalArrow_comp]
  exact congrArg (verticalArrow B M.base) (square M.base M.fiber)

end SHIGURE.PolynomialRealizations.FixedShared
