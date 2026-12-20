import Formal.SHIGURE.Part5.Geometry.ScalarRegular
import Formal.SHIGURE.Part5.Geometry.ScalarTraceChange
import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProductChange

/-!
# 構成16.8・定理16.9　第6章の実現から生成する診断複体と係数変更

## Implementation notes

固定した実現上で、読み出しの種類・入力の列・出力の種を各組 `(ℓ,s)` ごとに選ぶ。
三つの読み出しの和型を帰納型で書くと、必要な基底と入力切断を式と一緒に保持できる。
族全体に基底を指定するとトレースだけの族でも大域的な自由性が必要になる。
評価後のスカラーだけを係数環の射で移す方法では、移した実現で同じ式を評価したことが
分からないので、先に式のデータを移し、それから評価と可換であることを示す。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.RealizationFamilies SHIGURE.TensorRealization SHIGURE.SmallEtale
open scoped TensorProduct

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {sig : Signature.{u}} {k A : Type u} [CommRing k] [CommRing A]
  {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {c : k →+* A}

/-- 構成16.8 の三種の正則読み出しの入力。有限式は定義6.1 のアフィン実現で解釈する。 -/
inductive AffineReading (D : AffineRealization P rank c) : Type u where
  /-- 多項式チャート上で出力座標と入力単項式を選ぶ。 -/
  | coefficient {Γ : List sig.SortType} {r : sig.SortType}
      (b : ∀ i, Module.Basis (Fin (rank i)) A (D.obj.carrier i))
      (t : PolynomialTerm k sig Γ r) (j : Fin (rank r))
      (m : PolynomialInputCoordinates rank Γ →₀ ℕ)
  /-- 名前付き基底と入力切断を指定して出力の成分を読む。 -/
  | component {Γ : List sig.SortType} {r : sig.SortType}
      (b : ∀ i, Module.Basis (Fin (rank i)) A (D.obj.carrier i))
      (t : PolynomialTerm k sig Γ r) (j : Fin (rank r))
      (x : ∀ i : TensorPosition Γ, D.obj.carrier i.1)
  /-- 有限局所自由な担体の自己準同型を与える式を選ぶ。階数は零でもよい。 -/
  | trace {r : sig.SortType} (t : TensorExpression k sig (.sort r) (.sort r))

namespace AffineReading

variable {D : AffineRealization P rank c}

/-- 構成16.8 の正則関数。トレースに使う有限局所自由性は第6章の実現から得る。 -/
def eval : AffineReading D → A
  | .coefficient b t j m => termCoefficient D b t j m
  | .component b t j x => termComponent D b t j x
  | .trace t => affineTrace D t

variable (B : Type u) [CommRing B] [Algebra A B]

/-- 定理16.9 の任意のアフィン基底変更で同じ式を使う。構成16.8 の指定基底と
入力切断も第6章の実現と一緒にテンソル積に移す。 -/
def baseChange : AffineReading D → AffineReading ((affineBaseChange (S := B) P rank c).obj D)
  | .coefficient b t j m => .coefficient (extendedBasis D.obj b) t j m
  | .component b t j x =>
      .component (extendedBasis D.obj b) t j (fun i => (1 : B) ⊗ₜ[A] x i)
  | .trace t => .trace t

/-- 構成16.8 の各読み出しを基底変更後の実現で評価すると、元の値の像になる。
定理16.9 の実現係数の射には平坦性を仮定しない。 -/
theorem eval_baseChange (a : AffineReading D) :
    (a.baseChange B).eval = algebraMap A B a.eval := by
  cases a with
  | coefficient b t j m => exact (termCoefficient_baseChange (B := B) D b t j m).symm
  | component b t j x => exact (termComponent_baseChange (B := B) D b t j x).symm
  | trace t => exact affineTrace_baseChange B D t

open RootFamily

variable {L S : Type u} [Finite S] (a : L → S → AffineReading D)

/-- 定理16.9 の根多項式の係数変更。構成16.8 の有限支持の各因子に
`eval_baseChange` を適用するので、異なる種類の読み出しを同じ積に含められる。 -/
theorem product_map (l : L) (V : Set S) :
    (product (linear fun i s => (a i s).eval) l V).map (algebraMap A B) =
      product (linear fun i s => ((a i s).baseChange B).eval) l V :=
  linear_map (algebraMap A B) (fun i s => (eval_baseChange B (a i s)).symm) l V

attribute [local instance] hasSheafifyModule

variable [Finite L] {K : Cells.{u}} (Λ : Type u) [Ring Λ] (U : Support K S) (h : U.FaceMono)

local notation "g" => Spec.map (ofHom (algebraMap A B))

/-- 定理16.9 のアフィン基底変更同型。構成16.8 の有限な添字と面に沿い単調な支持を
固定し、第6章の実現で生成した診断複体の étale 逆像を、移した実現で生成し直した
診断複体と同定する。微分との整合は補題D.1 の支持の制限との可換性に由来する。 -/
def changeComplexIso :
    (((change g).sheafPullback (ModuleCat.{u+1} Λ)
      (Spec (.of A)).smallEtaleTopology (Spec (.of B)).smallEtaleTopology).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (scalarComplex (𝟙 (Spec (.of A))) (fun l s => (a l s).eval) Λ U h) ≅
        scalarComplex (𝟙 (Spec (.of B))) (fun l s => ((a l s).baseChange B).eval) Λ U h :=
  RootFamily.changeComplexIso _ _ _ _ (algebraMap A B) g
    ((Category.id_comp g).trans (Category.comp_id g).symm)
    (product_map B a) (product_monic (linear_monic _)) Λ U h

end AffineReading
end SHIGURE.Diagnostic.Scalar
