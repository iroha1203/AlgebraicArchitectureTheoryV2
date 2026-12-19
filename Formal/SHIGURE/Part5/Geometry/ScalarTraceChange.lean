import Formal.SHIGURE.Part5.Geometry.ScalarTrace
import Mathlib.RingTheory.TensorProduct.Free

/-!
# 構成16.8 と定理16.9　トレースと実現係数の変更

## Implementation notes

有限自由加群への分裂をテンソル積に移す。分裂の等式が保たれるため、
係数変更の平坦性も、担体の大域基底も仮定せずに行列の公式を適用できる。
第6章の実現族には `affineBaseChange` を使い、式の評価がテンソル積による
延長に一致することを、トレースを取る前の自己準同型についても示す。
-/

open SHIGURE.CoefficientDescent SHIGURE.RealizationFamilies SHIGURE.TensorRealization
open scoped TensorProduct

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Type u) [CommRing B] [Algebra A B]

/-- 構成16.8 の担体の係数変更に使う補題。第6章の有限射影性の判定を用いる。 -/
theorem finiteLocallyFree_baseChange (h : FiniteLocallyFree A M) :
    FiniteLocallyFree B (B ⊗[A] M) := by
  obtain ⟨hf, hp⟩ := finiteLocallyFree_iff_finite_projective.mp h
  exact finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩

/-- 構成16.8 のトレースは定理16.9 の任意の実現係数変更と可換。
有限局所自由性から得た分裂を両辺の計算に使う。 -/
theorem projectiveTrace_baseChange (h : FiniteLocallyFree A M) (T : Module.End A M) :
    projectiveTrace (finiteLocallyFree_baseChange B h) (T.baseChange B) =
      algebraMap A B (projectiveTrace h T) := by
  obtain ⟨n, p, i, hi⟩ := exists_free_split h
  let b := Pi.basisFun A (Fin n)
  have hB : p.baseChange B ∘ₗ i.baseChange B = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hi, LinearMap.baseChange_id]
  rw [projectiveTrace_eq_split (finiteLocallyFree_baseChange B h) _
      (Algebra.TensorProduct.basis B b) _ _ hB,
    projectiveTrace_eq_split h T b p i hi, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, LinearMap.toMatrix_baseChange, AddMonoidHom.map_trace]

variable {k : Type u} [CommRing k] {sig : Signature.{u}} {P : AffineLawPresentation k sig}
    {rank : sig.SortType → ℕ} {c : k →+* A} {s : sig.SortType}

/-- 構成16.8 と構成16.31 に共通の自己準同型の係数変更。
第6章のアフィン実現と原始操作の同じ有限式を、変更の前後で評価する。 -/
theorem affineEnd_baseChange (D : AffineRealization P rank c)
    (t : TensorExpression k sig (.sort s) (.sort s)) :
    (t.mapScalars ((algebraMap A B).comp c)).eval
        ((affineBaseChange (S := B) P rank c).obj D).obj =
      ((t.mapScalars c).eval D.obj).baseChange B := by
  change (t.mapScalars ((algebraMap A B).comp c)).eval (extendStructure A B D.obj) = _
  rw [← tensorExpression_mapScalars_comp, eval_mapScalars_eq_extendShapeMap]
  rfl

/-- 構成16.8 の第6章実現族から得る読み出しに対する定理16.9 の係数変更公式。
実現係数環の射は任意で、診断係数環の変更は含まない。 -/
theorem affineTrace_baseChange (D : AffineRealization P rank c)
    (t : TensorExpression k sig (.sort s) (.sort s)) :
    affineTrace ((affineBaseChange (S := B) P rank c).obj D) t =
      algebraMap A B (affineTrace D t) := by
  unfold affineTrace
  rw [affineEnd_baseChange B D t]
  exact projectiveTrace_baseChange B (D.property.1 s) ((t.mapScalars c).eval D.obj)

end SHIGURE.Diagnostic.Scalar
