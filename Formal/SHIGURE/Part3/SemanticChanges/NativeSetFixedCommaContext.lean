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

/-- Theorem 7.6 Set transport. The supported pullback square gives a comma functor on states and
invertible comparison pairs over the chosen index arrow. -/
def restrictFixedComma :
    Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.large.map v))) ⥤
      Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.small.map v))) :=
  FixedPrimitiveChange.nativeTransport (R.atIndex D i) (R.atIndex D k)
    (eqToIso (R.pullback_square D v))

/-- Theorem 7.6 state rule. The pullback square supplies the endpoint cast needed after applying the
source restriction to a state map. -/
theorem restrictFixedComma_state
    (X : Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D (R.large.map v)))) :
    ((R.restrictFixedComma D v).obj X).of.hom =
      (R.atIndex D i).map X.of.hom ≫ eqToHom (Functor.congr_obj (R.pullback_square D v) X.of.right) := by
  have read := FixedPrimitiveChange.nativeTransport_hom (R.atIndex D i) (R.atIndex D k)
    (eqToIso (R.pullback_square D v)) X
  rw [eqToIso.hom, eqToHom_app] at read
  exact read

/-- Theorem 7.6 comparison functor. Use the two fixed interpretation equivalences to transfer comma
restriction back to mixed models. -/
def restrictFixedCore :
    Core (ComparisonFixedModel (R.large.map v) D) ⥤ Core (ComparisonFixedModel (R.small.map v) D) :=
  FixedPrimitiveChange.presentTransport (comparisonCoreEquivalence (R.large.map v) D)
    (comparisonCoreEquivalence (R.small.map v) D) (R.restrictFixedComma D v)

/-- Theorem 7.6 evaluation cell. The smaller comparison equivalence supplies the counit that removes
reconstruction after supported restriction. -/
def restrictFixedCoreEvaluation :
    R.restrictFixedCore D v ⋙ (comparisonCoreEquivalence (R.small.map v) D).functor ≅
      (comparisonCoreEquivalence (R.large.map v) D).functor ⋙ R.restrictFixedComma D v :=
  FixedPrimitiveChange.presentTransportEvaluation (comparisonCoreEquivalence (R.large.map v) D)
    (comparisonCoreEquivalence (R.small.map v) D) (R.restrictFixedComma D v)

/-- Theorem 7.6 object rule. Exact recovery in the smaller context identifies both independent
endpoints and the state of the restricted comma object. -/
theorem restrictFixedCore_obj (X : Core (ComparisonFixedModel (R.large.map v) D)) :
    (comparisonCoreEquivalence (R.small.map v) D).functor.obj ((R.restrictFixedCore D v).obj X) =
      (R.restrictFixedComma D v).obj
        ((comparisonCoreEquivalence (R.large.map v) D).functor.obj X) :=
  comparisonCoreEquivalence_obj_inverse_obj (R.small.map v) D _

/-- Theorem 7.6 fiber restriction. The strict Hom correspondence realizes the transported state map
over the two separately restricted endpoints. -/
theorem restrictFixedFiber
    (A : (R.large.obj i).fixedModels D) (B : (R.large.obj k).fixedModels D)
    (X : StrictEndpointFiber (R.large.map v) D A B) :
    ∃ Y : StrictEndpointFiber (R.small.map v) D ((R.atIndex D i).obj A) ((R.atIndex D k).obj B),
      strictEndpointHomEquiv (R.small.map v) D _ _ Y =
        (R.atIndex D i).map (strictEndpointHomEquiv (R.large.map v) D A B X) ≫
          eqToHom (Functor.congr_obj (R.pullback_square D v) B) :=
  (strictEndpointHomEquiv (R.small.map v) D _ _).surjective _

end SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained
