import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackState

/-! # Whole original generator comparison along the affine pullback -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Convert the scalar square using the actual native inclusions at two fixed
theory indices before specializing to any affine model or coefficient ring. -/
private theorem generatorSquareOfFiberComparisons {Y : Scheme.{u}}
    {U V : TotalCategory (sheafPolynomialDiagramSemantics Y)} (H : U ⟶ V)
    (c : (sheafPolynomialDiagramSemantics Y).obj ⟨op U.base⟩)
    (d : (sheafPolynomialDiagramSemantics Y).obj ⟨op V.base⟩)
    (K : (⟨U.base, c⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨V.base, d⟩)
    (same : K.base = H.base) (a : U.fiber ≅ c) (b : V.fiber ≅ d)
    (recover : ∀ s, HEq (H.fiber.onSort s)
      (a.hom.onSort s ≫ K.fiber.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map K.base.op.toLoc).toFunctor.map b.inv).onSort s)) :
    nativeWholeRecoveryFormula H K
      ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) U.base).mapIso a)
      ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) V.base).mapIso b) :=
  nativeWholeObjectsRecoverySquare H ⟨U.base, c⟩ ⟨V.base, d⟩ rfl rfl K
    ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) U.base).mapIso a)
    ((Pseudofunctor.CoGrothendieck.ι (sheafPolynomialDiagramSemantics Y) V.base).mapIso b)
    same a b rfl (by rfl) rfl (by rfl) recover

/-- The whole native coefficient action of an original bounded mixed H
commutes with the same pullback model comparisons, for every H. -/
theorem boundedGeneratorPullbackSquare {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature}
    {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (H : SheafPolynomialChange i A B) :
    nativeWholeRecoveryFormula
      ((nativePolynomialPullback f).map
        (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H))
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i
        (A.pullback f) (B.pullback f) (H.pullback f))
      (boundedPullbackVertexIso (S := S) f A) (boundedPullbackVertexIso (S := T) f B) :=
  generatorSquareOfFiberComparisons (Y := Y)
    ((nativePolynomialPullback f).map (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H))
    (LocallyFreePolynomialModels.ofBounded (A.pullback f))
    (LocallyFreePolynomialModels.ofBounded (B.pullback f))
    (boundedPulledGenerator (S := S) (T := T) f i A B H) rfl
    (boundedPullbackFiberIso (S := S) f A) (boundedPullbackFiberIso (S := T) f B)
    (boundedGeneratorPullbackScalar (S := S) (T := T) f i A B H)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
