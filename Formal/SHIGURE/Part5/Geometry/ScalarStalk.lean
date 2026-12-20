import Formal.SHIGURE.Part5.Geometry.RootStalkComplex
import Formal.SHIGURE.Part5.Geometry.ScalarDifferential

/-!
# 構成16.8・D.7　正則読み出しの診断複体の茎

## Implementation notes

根をラベルの値として解釈する段階で一次因子の積に特殊化する。
多項式の重複度を保持した構成16.8 の層の茎から、重複のない定義16.1 の座標への
同型を与える。値域の宇宙の移動は `Scalar.evalAt_down` で取り除ける。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A Ω : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}} (t : B ⟶ Spec (.of A))
  {S L : Type u} [Finite S] (a : L → S → A) (Λ : Type u) [CommRing Λ]
  (x : Spec (.of Ω) ⟶ B) [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理16.9 の主張。構成16.8 の正則読み出しを幾何点で評価して
定義16.1 の入力を作り、そこから再生成した Law 値診断複体が茎に一致する。
幾何点と係数写像の関係だけを指定する。 -/
def scalarStalkIso (b : A →+* Ω) (hb : Spec.map (ofHom b) = x ≫ t) :
    ((point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (scalarComplex t a Λ U h) ≅ (Scalar.input (Scalar.evalAt a b) U h).complex Λ :=
  stalkComplexIso t (product (linear a)) (product_dvd (linear a)) Λ x U h b hb
    (product_monic (linear_monic a)) ≪≫ Scalar.complexIso a b Λ U h

/-- 定理16.9 の任意の幾何点について係数写像を復元し、診断複体の茎を計算する。 -/
def scalarStalk :
    ((point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (scalarComplex t a Λ U h) ≅
      (Scalar.input (Scalar.evalAt a (atPoint (x ≫ t))) U h).complex Λ :=
  scalarStalkIso t a Λ x U h (atPoint (x ≫ t)) (spec_atPoint _)

/-- 定理16.9 の茎での同型は、根の関数への評価に続けてラベルを並べ替える。 -/
theorem scalarStalkIso_hom (b : A →+* Ω) (hb : Spec.map (ofHom b) = x ≫ t) :
    (scalarStalkIso t a Λ x U h b hb).hom =
      (stalkComplexIso t (product (linear a)) (product_dvd (linear a)) Λ x U h b hb
        (product_monic (linear_monic a))).hom ≫ (Scalar.complexIso a b Λ U h).hom := rfl

end SHIGURE.Diagnostic.RootFamily
