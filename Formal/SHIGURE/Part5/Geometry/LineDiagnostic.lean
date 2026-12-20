import Formal.SHIGURE.Part5.Geometry.LineRead
import Formal.SHIGURE.Part5.Geometry.LineScheme
import Formal.SHIGURE.Part5.Geometry.ScalarDimension

/-!
# 定理D.3　原始表示から得る診断複体

## Implementation notes

実現スキームを指定生成元のチャートで Spec A に同定して診断複体を記述する。
原始式から求めた係数を使う複体を先に定義し、次に元の環で指定した値による複体と
一致することを示す。読み出しの式は各セルの支持によらず共通に選ぶ。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q))

open RootFamily

variable {L S : Type u} [Finite S] [Finite L] {K : Cells.{u}} (a : L → S → A)
  (Λ : Type u) [CommRing Λ] (U : Support K S) (h : U.FaceMono)

/-- 定理D.3 の有限表示の普遍実現上の原始読み出しによる構成16.8 の複体。 -/
abbrev diagnostic :=
  scalarComplex (𝟙 (Spec (.of A))) (fun l s => readout P (a l s)) Λ U h

/-- 定理D.3 の元の値による複体を、同じ原始表示の定める複体から回収する。 -/
theorem diagnostic_eq :
    diagnostic P a Λ U h = scalarComplex (𝟙 (Spec (.of A))) a Λ U h := by
  have e : (fun l s => readout P (a l s)) = a := by
    funext l s
    exact readout_eq P _
  rw [diagnostic, e]

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 定理D.3 の普遍実現上の診断複体の茎。 -/
abbrev fiber :=
  ((SmallEtale.point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (diagnostic P a Λ U h)

/-- 定理D.3 の一次診断次元の計算に使う茎。任意の点で原始式を通常の値に戻せる。 -/
theorem fiber_eq : fiber P a Λ U h x = scalarFiber a Λ U h x := by
  rw [fiber, diagnostic_eq]


/-- 定理D.3 で生成元付き実現スキーム全体に構成16.8 を適用した複体。
`schemeIso` の構造射を保つ同型から有限表示のスペクトラムへの射を得る。 -/
abbrev onRealizations :=
  scalarComplex (schemeIso P).hom.left (fun l s => readout P (a l s)) Λ U h

/-- 定理D.3 で任意の幾何点を生成元付き実現スキームへ送り、同じ原始読み出しの
複体の茎を、有限表示の代数の値から計算する。 -/
def onRealizationsIso :
    ((SmallEtale.point (x ≫ (schemeIso P).inv.left)).sheafFiber.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (onRealizations P a Λ U h) ≅
      (Scalar.input (Scalar.evalAt a (SmallEtale.atPoint x)) U h).complex Λ := by
  have e : (fun l s => readout P (a l s)) = a := by
    funext l s
    exact readout_eq P _
  rw [onRealizations, e]
  refine scalarStalkIso _ _ _ _ _ _ _ ?_
  let j := (Over.forget (Spec (.of k))).mapIso (schemeIso P)
  rw [SmallEtale.spec_atPoint, Category.assoc]
  exact (Category.comp_id x).symm.trans (congrArg (fun e => x ≫ e) j.inv_hom_id.symm)

end SHIGURE.Diagnostic.Line
