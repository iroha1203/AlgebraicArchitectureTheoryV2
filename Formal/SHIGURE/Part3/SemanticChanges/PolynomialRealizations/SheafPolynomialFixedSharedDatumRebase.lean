import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedDatumPoint
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotal

/-! # Rebase the original fixed polynomial total category along a shared datum isomorphism -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {X : Scheme.{u}} {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K) {d d' : SharedModels X K} (e : d ≅ d')

/-- Replace the actual shared data of any original whole model, at its
original theory, with an isomorphism whose whole reduct is the given iso. -/
def rebaseTotalPoint (A : FixedTotal D U d) :
    Σ B : FixedTotal D U d', {u : A.val ≅ B.val //
      (totalReduct D U X).map u.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom} := by
  let T := (ContextFamilies.chosenTheory D U.ctx).obj A.val.base
  let names := U.names A.val.base
  let comparison : (namedReduct (T := T) names.val).obj A.val.fiber ≅ d' :=
    eqToIso A.property ≪≫ e
  let moved := replaceNamedDatumPoint (T := T) names A.val.fiber d' comparison
  let target : FixedTotal D U d' := ⟨⟨A.val.base, moved.1.val⟩, moved.1.property⟩
  let modelIso : A.val ≅ target.val :=
    (Pseudofunctor.CoGrothendieck.ι (chosenModels D U.ctx X).toPseudoFunctor' A.val.base).mapIso moved.2.val
  refine ⟨target, modelIso, ?_⟩
  change (ordinaryTotalReduct (chosenModels D U.ctx X) (SharedModels X K)
    (reductTransformation D U X)).map
      (verticalArrow (chosenModels D U.ctx X) A.val.base moved.2.val.hom) ≫
      eqToHom moved.1.property = eqToHom A.property ≫ e.hom
  rw [ordinaryTotalReduct_vertical]
  exact moved.2.property

/-- All original whole changes are rebased to the strict target datum by
conjugating with the native model comparisons. -/
def rebaseTotal : FixedTotal D U d ⥤ FixedTotal D U d' :=
  conjugateFiberMaps (totalReduct D U X) e (rebaseTotalPoint D U e)

/-- The actual model comparisons are natural on whole original changes. -/
def rebaseTotalInclusion :
    Functor.Fiber.fiberInclusion (p := totalReduct D U X) (S := d) ≅
      rebaseTotal D U e ⋙ Functor.Fiber.fiberInclusion (p := totalReduct D U X) (S := d') :=
  conjugateFiberInclusion (totalReduct D U X) e (rebaseTotalPoint D U e)

end SHIGURE.PolynomialRealizations.FixedShared
