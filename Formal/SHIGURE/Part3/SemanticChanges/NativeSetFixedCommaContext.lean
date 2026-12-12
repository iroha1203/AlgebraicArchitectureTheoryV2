import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCoreEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContext
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport

/-! # 第7章定理7.6の固定解釈における支持付き制限

## Implementation notes

理論同型を許す全体圏と固定解釈の比較を区別するため、
実際の両端の制限と引戻し正方形から Comma.map を構成する。比較表示側へは
両端も H も全体で回復する既存の逆関手を使う。
-/

universe u j h

noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained
open CategoryTheory SetTheory LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
  (R : Retained (K := K) S U V inside) (D : Structure K) {i k : J} (v : i ⟶ k)

/-- 定理7.6。支持付き制限は両端の全比較と状態射を同じ正方形で運ぶ。 -/
def restrictFixedComma :
    Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.large.map v))) ⥤
      Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.small.map v))) :=
  FixedPrimitiveChange.nativeTransport (R.atIndex D i) (R.atIndex D k)
    (eqToIso (R.pullback_square D v))

/-- 定理7.6。制限した状態射は元の状態射の制限と引戻し比較との合成。 -/
theorem restrictFixedComma_state
    (X : Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.large.map v)))) :
    ((R.restrictFixedComma D v).obj X).of.hom =
      (R.atIndex D i).map X.of.hom ≫ eqToHom (Functor.congr_obj (R.pullback_square D v) X.of.right) := by
  have read := FixedPrimitiveChange.nativeTransport_hom (R.atIndex D i) (R.atIndex D k)
    (eqToIso (R.pullback_square D v)) X
  rw [eqToIso.hom, eqToHom_app] at read
  exact read

/-- 定理7.6。固定解釈の比較 groupoid で、任意の同型対を小さい文脈へ制限する。 -/
def restrictFixedCore :
    Core (ComparisonFixedModel (R.large.map v) D) ⥤ Core (ComparisonFixedModel (R.small.map v) D) :=
  FixedPrimitiveChange.presentTransport (comparisonCoreEquivalence (R.large.map v) D)
    (comparisonCoreEquivalence (R.small.map v) D) (R.restrictFixedComma D v)

/-- 定理7.6。全比較上の評価正方形に必要な同型を既存の余単位から得る。 -/
def restrictFixedCoreEvaluation :
    R.restrictFixedCore D v ⋙ (comparisonCoreEquivalence (R.small.map v) D).functor ≅
      (comparisonCoreEquivalence (R.large.map v) D).functor ⋙ R.restrictFixedComma D v :=
  FixedPrimitiveChange.presentTransportEvaluation (comparisonCoreEquivalence (R.large.map v) D)
    (comparisonCoreEquivalence (R.small.map v) D) (R.restrictFixedComma D v)

/-- 定理7.6。固定解釈では比較だけでなく、制限後の三つ組全体の等号を得る。 -/
theorem restrictFixedCore_obj (X : Core (ComparisonFixedModel (R.large.map v) D)) :
    (comparisonCoreEquivalence (R.small.map v) D).functor.obj ((R.restrictFixedCore D v).obj X) =
      (R.restrictFixedComma D v).obj
        ((comparisonCoreEquivalence (R.large.map v) D).functor.obj X) :=
  comparisonCoreEquivalence_obj_inverse_obj (R.small.map v) D _

/-- 定理7.6。厳密固定ファイバーの任意の元から、同じ状態射を小さい両端で回復する。 -/
theorem restrictFixedFiber
    (A : (R.large.obj i).fixedModels D) (B : (R.large.obj k).fixedModels D)
    (X : StrictEndpointFiber (R.large.map v) D A B) :
    ∃ Y : StrictEndpointFiber (R.small.map v) D ((R.atIndex D i).obj A) ((R.atIndex D k).obj B),
      strictEndpointHomEquiv (R.small.map v) D _ _ Y =
        (R.atIndex D i).map (strictEndpointHomEquiv (R.large.map v) D A B X) ≫
          eqToHom (Functor.congr_obj (R.pullback_square D v) B) :=
  (strictEndpointHomEquiv (R.small.map v) D _ _).surjective _

end SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained
