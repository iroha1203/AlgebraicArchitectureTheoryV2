import Formal.SHIGURE.Part5.Transport.CopyingScalarSections

/-!
# 定理14.2　重なり上の項の値とスカラー読取

## Implementation notes

重なりに制限した二つの分裂同型は、異なるモデルを値に取ってよい。
第4章の複製方式では、まず同じ値 sort の切断を遷移同型で同一視し、
その後に一方の表示でスカラーを読む。表示間の写像を一つの集合写像に
限定すると、テストの成分によって状態名の置換が異なる場合を扱えない。
-/

open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section
namespace SHIGURE.Transport
open Copying

variable {X : Scheme.{u}} {σ : Signature.{u}}
  {A : SheafStructure σ (Scheme.zariskiTopology.over X)}
  (N P : Structure σ) (φ : A ≅ constantStructure X N) (ψ : A ≅ constantStructure X P)

/-- 定理14.2の重なり上の遷移を、任意の共通テストの切断に作用させる。 -/
def copyingTransition (U : Over X) (s : σ.SortType) :
    LocallyConstant U.left (N.carrier s) → LocallyConstant U.left (P.carrier s) :=
  ((φ.inv ≫ ψ.hom).onSort s).val.app (op U)

/-- 同じ切断を二通りに表示すると、重なり上の遷移が両者を結ぶ。 -/
theorem copyingTransition_apply (U : Over X) (s : σ.SortType)
    (x : (A.sections (op U)).carrier s) :
    copyingTransition N P φ ψ U s ((φ.hom.onSort s).val.app (op U) x) =
      (ψ.hom.onSort s).val.app (op U) x := by
  have h : φ.hom ≫ φ.inv ≫ ψ.hom = ψ.hom := by
    rw [← Category.assoc, φ.hom_inv_id, Category.id_comp]
  exact congrArg (fun m => (m.onSort s).val.app (op U) x) h

variable (q : OrderedEquation σ) (U : Over X) (x : q.jointInputs (A.sections (op U)))

/-- 各点での評価に構造保存を使い、分裂表示で元の指定等式の両辺を回復する。 -/
theorem copyingChartInput_values :
    (copyingChartInput N φ.hom q U x).map (q.leftValue N) =
        (φ.hom.onSort q.result).val.app (op U) (q.leftValue (A.sections (op U)) x) ∧
      (copyingChartInput N φ.hom q U x).map (q.rightValue N) =
        (φ.hom.onSort q.result).val.app (op U) (q.rightValue (A.sections (op U)) x) := by
  let h (z : U.left) :=
    (evaluateConstantSections N U z).comp (SheafStructure.Hom.sections φ.hom (op U))
  exact ⟨LocallyConstant.ext fun z => ((h z).eval_get_map q.left x.val x.property.2.1).symm,
    LocallyConstant.ext fun z => ((h z).eval_get_map q.right x.val x.property.2.2).symm⟩

/-- 遷移で左右の項の値がそれぞれ一致する。項には部分操作も現れうる。 -/
theorem copyingTransition_values :
    copyingTransition N P φ ψ U q.result ((copyingChartInput N φ.hom q U x).map (q.leftValue N)) =
        (copyingChartInput P ψ.hom q U x).map (q.leftValue P) ∧
      copyingTransition N P φ ψ U q.result ((copyingChartInput N φ.hom q U x).map (q.rightValue N)) =
        (copyingChartInput P ψ.hom q U x).map (q.rightValue P) := by
  obtain ⟨hl, hr⟩ := copyingChartInput_values N φ q U x
  obtain ⟨hl', hr'⟩ := copyingChartInput_values P ψ q U x
  rw [hl, hr, hl', hr']
  exact ⟨copyingTransition_apply N P φ ψ U _ _, copyingTransition_apply N P φ ψ U _ _⟩

/-- 二つの被覆片に持ち上がるテストに対し、各分裂表示を同じ制限対象まで引き戻す。
テストの射の可換性から、片を経由した制限と直接の制限を同定する。 -/
def copyingCommonChart {V W : Over X} (p : W ⟶ V)
    (c : restrictStructure V.hom A ≅ constantStructure V.left N) :
    restrictStructure W.hom A ≅ constantStructure W.left N :=
  eqToIso (congrArg (fun f => restrictStructure f A) (Over.w p).symm) ≪≫
    (eqToIso (restrictStructure_comp p.left V.hom A)).symm ≪≫
    (restrictStructureFunctor σ p.left).mapIso c ≪≫
    eqToIso (restrictConstantStructure p.left N)

section Affine

variable {S T : Theory.{u}} (i : Interpretation S T) (M : Model T)
  {B : SheafStructure S.signature (Scheme.zariskiTopology.over X)}
  (L : Structure S.signature) {V₁ V₂ W : Over X} (p₁ : W ⟶ V₁) (p₂ : W ⟶ V₂)
  (c₁ : restrictStructure V₁.hom B ≅ constantStructure V₁.left L)
  (c₂ : restrictStructure V₂.hom B ≅ constantStructure V₂.left (i.pullbackModel M).obj)
  (e : OrderedEquation S.signature) [r : CommRing (M.obj.carrier (i.onSort e.result))]
  {R R' : Type u} [CommRing R] [CommRing R']

/-- 定理14.2の重なりでのスカラー公式。第一の表示の両辺を第二の表示で読み、
係数変更を施した差が、第二の表示で像の入力に翻訳式を適用した残差に一致する。 -/
theorem copyingScalar_overlap_residual (κ : M.obj.carrier (i.onSort e.result) →+* R)
    (t : Spec (CommRingCat.of R) ⟶ W.left) (b : R →+* R')
    (y : e.jointInputs ((restrictStructure W.hom B).sections (op (Over.mk t)))) :
    let D := (i.pullbackModel M).obj
    let α := copyingCommonChart (A := B) L p₁ c₁
    let β := copyingCommonChart (A := B) D p₂ c₂
    let g := copyingTransition L D α β (Over.mk t) e.result
    let a := copyingChartInput L α.hom e (Over.mk t) y
    copyingScalar (b.comp κ) (@OrderedEquation.residual _ (translateEquation i e) M.obj r)
        ((copyingAffineInput D β.hom e t b y).map (translateInput i M e)) =
      b (copyingScalar κ id (g (a.map (e.leftValue L))) -
        copyingScalar κ id (g (a.map (e.rightValue L)))) := by
  intro D α β g a
  obtain ⟨hl, hr⟩ := copyingTransition_values L D α β e (Over.mk t) y
  dsimp only [g, a]
  rw [hl, hr, copyingScalar_map κ id, copyingScalar_map κ id, copyingAffineInput_eq_comap]
  exact copyingScalar_change_residual i M e κ b (copyingChartInput D β.hom e (Over.mk t) y)

end Affine
end SHIGURE.Transport
