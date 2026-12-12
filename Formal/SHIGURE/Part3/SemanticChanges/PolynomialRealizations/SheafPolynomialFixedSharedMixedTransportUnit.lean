import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedPasting

/-! # Preservation of the coefficient unit under passage to fixed data -/

namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges NativeFixedReduct
open CategoryTheory.Functor.Fiber

/-- Theorem 7.6. The unit equation descends from the total categories using
the same inclusion squares of Constructions 7.4–7.5 as the tower equation. -/
theorem mixedTransportUnit {A B X : Type*} [Category* A] [Category* B] [Category* X]
    (a : A ⥤ X) (b : B ⥤ X) (P : A ⥤ B) (p : a ⋙ 𝟭 X = P ⋙ b) (x : X)
    (F : A ⥤ A) (F' : B ⥤ B) (α : P ⋙ F' ≅ F ⋙ P) (u : F ≅ 𝟭 A) (v : F' ≅ 𝟭 B)
    (f : a.Fiber x ⥤ a.Fiber x) (f' : b.Fiber x ⥤ b.Fiber x)
    (iF : fiberInclusion ⋙ F ≅ f ⋙ fiberInclusion)
    (jF : fiberInclusion ⋙ F' ≅ f' ⋙ fiberInclusion)
    (α' : transport a b P (𝟭 X) p x ⋙ f' ≅ f ⋙ transport a b P (𝟭 X) p x)
    (u' : f ≅ 𝟭 _) (v' : f' ≅ 𝟭 _)
    (square : ContextInclusionLaw a b a b P P p p x x F F' α f f' iF jF α')
    (left : ContextUnitLaw fiberInclusion (F := f) (G := F) iF u' u)
    (right : ContextUnitLaw fiberInclusion (F := f') (G := F') jF v' v)
    (native : ContextUnitLaw P α u v) :
    ContextUnitLaw (transport a b P (𝟭 X) p x) α' u' v' := by
  intro M
  let N := (transport a b P (𝟭 X) p x).obj M
  apply Subtype.ext
  exact refixedContextUnit P (jF.app N) (iF.hom.app M) (α'.hom.app M).val
    (u'.hom.app M).val (v'.hom.app N).val (square M) (left M) (right N) (native M.val)

end SHIGURE.PolynomialRealizations.FixedShared
