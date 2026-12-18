import Formal.SHIGURE.Part2.Recovery.QuantityReading
import Formal.SHIGURE.Part5.Transport.Residual

/-!
# 定理14.2　複製点でのスカラー読取と環値残差

## Implementation notes

第4章の定理4.12末尾に従い、値 sort の元を複製した後に定理4.9の比較で
スカラーを読む。局所分裂表示の各アフィンテストで係数射 κ を明示し、
係数変更 b の後には b ∘ κ を用いる。元のモデルとその値 sort は固定する。
局所定数な入力を定理4.3の分割点に対応させるので、異なる開閉成分が
異なる入力を選ぶ場合も、係数変更で成分が消える場合も同じ式で扱える。
-/

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport
open Copying TensorRealization

variable {k R R' X Y : Type u} [CommRing k] [CommRing R] [CommRing R']

/-- 定理4.12末尾のスカラー読取。アフィンテストの切断を定数スキームの点に戻す。 -/
def copyingScalar (κ : k →+* R) (q : X → k)
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) : R :=
  letI := κ.toAlgebra
  readQuantityScalar q ((constantPointLabelsEquiv (specOver (k := k) R) X).symm a)

/-- 定理4.9の比較の係数は、入力切断の各ファイバーを切り出す冪等元である。 -/
theorem copyingScalar_sum (κ : k →+* R) (q : X → k)
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) :
    copyingScalar κ q a = (labelCoefficients a).sum (fun x r => r * κ (q x)) := by
  letI := κ.toAlgebra
  let p := (constantPointLabelsEquiv (specOver (k := k) R) X).symm a
  have h : sourceLabels (relativeCopyingPointEquiv (algebraMap k R) X p) PUnit.unit = a := by
    simp only [sourceLabels, relativeCopyingPointEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    let e := constantPointLabelsEquiv (Over.mk (𝟙 (Spec (CommRingCat.of R)))) X
    let d := constantPointLabelsEquiv (specOver (k := k) R) X
    change e (e.symm (d p)) = a
    exact (e.apply_symm_apply _).trans (d.apply_symm_apply a)
  change readQuantityScalar q p = _
  rw [readQuantityScalar_sum]
  exact congrArg (fun l => (labelCoefficients l).sum (fun x r => r * κ (q x))) h

/-- 定数スキームの射の合成を用い、入力の翻訳を量の前合成に移す。 -/
theorem copyingScalar_map (κ : k →+* R) (q : Y → k) (g : X → Y)
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) :
    copyingScalar κ q (a.map g) = copyingScalar κ (q ∘ g) a := by
  letI := κ.toAlgebra
  let d := constantPointLabelsEquiv (specOver (k := k) R) X
  let e := constantPointLabelsEquiv (specOver (k := k) R) Y
  have h : e.symm (a.map g) = d.symm a ≫ mapStateSchemes (Spec (CommRingCat.of k)) g := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply LocallyConstant.ext
    intro z
    change g (a z) = stateLabel ((mapStateSchemes (Spec (CommRingCat.of k)) g).left
      ((d.symm a).left z))
    rw [stateLabel_mapStateSchemes]
    exact congrArg g (DFunLike.congr_fun (d.apply_symm_apply a) z).symm
  change readQuantityScalar q (e.symm (a.map g)) = readQuantityScalar (q ∘ g) (d.symm a)
  rw [h, readQuantityScalar, readQuantityScalar, mapStateSchemes_comp, Category.assoc]

/-- 定理14.2の係数変更で分割点の各冪等元に環射が作用する。 -/
theorem copying_labelCoefficients_comap (b : R →+* R')
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) :
    let f := Spec.map (CommRingCat.ofHom b)
    labelCoefficients (R := R') (a.comap ⟨f, f.continuous⟩) =
      mapRowCoefficients b (labelCoefficients a) := by
  intro f
  apply Finsupp.ext
  intro x
  let a' : LocallyConstant (Spec (CommRingCat.of R')) X := a.comap ⟨f, f.continuous⟩
  apply idempotent_eq_of_basicOpen_iff (isCopyRow_labelCoefficients a' |>.1 x)
    (isCopyRow_mapRowCoefficients b (isCopyRow_labelCoefficients a) |>.1 x)
  intro p
  exact (mem_basicOpen_labelIdempotent a' x p).trans
    (mem_basicOpen_labelIdempotent a x (PrimeSpectrum.comap b p)).symm

/-- 定理14.2の量の公式。任意の係数変更で像の入力を読み、元の読取の像を得る。 -/
theorem copyingScalar_change (κ : k →+* R) (b : R →+* R') (q : X → k)
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) :
    let f := Spec.map (CommRingCat.ofHom b)
    copyingScalar (b.comp κ) q (a.comap ⟨f, f.continuous⟩) = b (copyingScalar κ q a) := by
  intro f
  rw [copyingScalar_sum, copyingScalar_sum, copying_labelCoefficients_comap b a, map_finsuppSum]
  unfold mapRowCoefficients
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
  exact congrArg (fun h => (labelCoefficients a).sum h)
    (funext fun x => funext fun r => (map_mul b r (κ (q x))).symm)

/-- 同一の分割点で第1章の順序付き差を読むと、両辺の読取の差になる。 -/
theorem copyingScalar_sub (κ : k →+* R) (l r : X → k)
    (a : LocallyConstant (Spec (CommRingCat.of R)) X) :
    copyingScalar κ (fun x => l x - r x) a = copyingScalar κ l a - copyingScalar κ r a := by
  simp only [copyingScalar_sum, Finsupp.sum, map_sub, mul_sub, Finset.sum_sub_distrib]

variable {S T : Theory.{u}} (i : Interpretation S T) (M : Model T)
  (q : OrderedEquation S.signature) [r : CommRing (M.obj.carrier (i.onSort q.result))]
  (κ : M.obj.carrier (i.onSort q.result) →+* R)

local notation "base" => ObjectProperty.FullSubcategory.obj (Interpretation.pullbackModel i M)

/-- 定理14.2の翻訳公式を分割点で示す。両項の定義域と前件は翻訳入力に引き継ぐ。 -/
theorem copyingScalar_pullback_residual
    (a : LocallyConstant (Spec (CommRingCat.of R)) (q.jointInputs base)) :
    copyingScalar κ (@OrderedEquation.residual _ q base r) a =
      copyingScalar κ (@OrderedEquation.residual _ (translateEquation i q) M.obj r)
        (a.map (translateInput i M q)) := by
  rw [copyingScalar_map]
  exact congrArg (fun h => copyingScalar κ h a) (funext (pullback_residual i M q))

/-- 定理14.2の環値残差。翻訳した等式を係数変更後に像の入力で評価すると、
引き戻した等式の両辺を元の係数で読んだ差の像に一致する。 -/
theorem copyingScalar_change_residual (b : R →+* R')
    (a : LocallyConstant (Spec (CommRingCat.of R)) (q.jointInputs base)) :
    let f := Spec.map (CommRingCat.ofHom b)
    copyingScalar (b.comp κ) (@OrderedEquation.residual _ (translateEquation i q) M.obj r)
        ((a.comap ⟨f, f.continuous⟩).map (translateInput i M q)) =
      b (copyingScalar κ (q.leftValue base) a - copyingScalar κ (q.rightValue base) a) := by
  intro f
  rw [← copyingScalar_pullback_residual i M q (b.comp κ),
    copyingScalar_change κ b]
  exact congrArg b (copyingScalar_sub κ (q.leftValue base) (q.rightValue base) a)

end SHIGURE.Transport
