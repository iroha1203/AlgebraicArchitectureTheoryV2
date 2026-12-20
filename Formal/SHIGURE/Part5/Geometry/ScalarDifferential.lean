import Formal.SHIGURE.Part5.Geometry.ScalarTerm

/-!
# 定理16.9　根集合上の関数の複体から Law 値診断複体へ

## Implementation notes

構成16.8 の微分を各セルと式に射影して可視ラベルの値で評価する。
根集合の包含は根そのものを変えないので、端点と三辺で同じラベルを参照できる。
全整数次数の零微分を個々に比較する代わりに、可換な二つの正方形を
短複体の同型にまとめ、定義16.1 の零延長関手を適用する。
-/

open CategoryTheory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {S L A Ω : Type u} [CommRing A] [Field Ω] (a : L → S → A) (b : A →+* Ω)
    (Λ : Type u) [CommRing Λ] [Finite S] [Finite L]
    {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理16.9 の `termEquiv` は端点差と可換。構成16.8 の支持の包含に沿って
可視な辺の値を両端で評価する。 -/
theorem termEquiv_d₀ (x : (CellSheaf.term (valuesFun a b Λ) U.v : ModuleCat.{u+1} Λ)) :
    termEquiv a b Λ U.e (CellSheaf.d₀ (valuesFun a b Λ) U h x) =
      Family.d0 (input (evalAt a b) U h).visible Λ (termEquiv a b Λ U.v x) := by
  funext w i
  rw [termEquiv_apply, ← ModuleCat.comp_apply, CellSheaf.d₀_proj, Family.d0_apply, Cells.d0_apply]
  rfl

/-- 定理16.9 の `termEquiv` は三辺の交代和と可換。構成16.8 の支持の包含に沿って
可視な面の値を三辺で評価する。 -/
theorem termEquiv_d₁ (x : (CellSheaf.term (valuesFun a b Λ) U.e : ModuleCat.{u+1} Λ)) :
    termEquiv a b Λ U.f (CellSheaf.d₁ (valuesFun a b Λ) U h x) =
      Family.d1 (input (evalAt a b) U h).visible Λ (termEquiv a b Λ U.e x) := by
  funext w i
  rw [termEquiv_apply, ← ModuleCat.comp_apply, CellSheaf.d₁_proj, Family.d1_apply, Cells.d1_apply]
  rfl

/-- 定理16.9 の各根の関数加群から定義16.1 の複体への同型。
構成16.8 の有限性と支持の包含を使い、幾何点の係数写像で読み出しを評価する。 -/
def complexIso :
    CellSheaf.complex (valuesFun a b Λ) U h ≅ (input (evalAt a b) U h).complex Λ :=
  Three.functor.mapIso (ShortComplex.isoMk
    (S₁ := CellSheaf.short (valuesFun a b Λ) U h)
    (S₂ := Family.short (input (evalAt a b) U h).visible Λ)
    (termEquiv a b Λ U.v).toModuleIso
    (termEquiv a b Λ U.e).toModuleIso
    (termEquiv a b Λ U.f).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext fun x => (termEquiv_d₀ a b Λ U h x).symm))
    (ModuleCat.hom_ext (LinearMap.ext fun x => (termEquiv_d₁ a b Λ U h x).symm)))

/-- 定理16.9 の `complexIso` の順写像の次数 0 成分。構成16.8 の頂点の支持を使う。 -/
theorem complexIso_hom_f_zero :
    (complexIso a b Λ U h).hom.f 0 = (termEquiv a b Λ U.v).toModuleIso.hom := rfl

/-- 定理16.9 の `complexIso` の順写像の次数 1 成分。構成16.8 の辺の支持を使う。 -/
theorem complexIso_hom_f_one :
    (complexIso a b Λ U h).hom.f 1 = (termEquiv a b Λ U.e).toModuleIso.hom := rfl

/-- 定理16.9 の `complexIso` の順写像の次数 2 成分。構成16.8 の面の支持を使う。 -/
theorem complexIso_hom_f_two :
    (complexIso a b Λ U h).hom.f 2 = (termEquiv a b Λ U.f).toModuleIso.hom := rfl

/-- 定理16.9 の `complexIso` の逆写像の次数 0 成分。構成16.8 の頂点の支持を使う。 -/
theorem complexIso_inv_f_zero :
    (complexIso a b Λ U h).inv.f 0 = (termEquiv a b Λ U.v).toModuleIso.inv := rfl

/-- 定理16.9 の `complexIso` の逆写像の次数 1 成分。構成16.8 の辺の支持を使う。 -/
theorem complexIso_inv_f_one :
    (complexIso a b Λ U h).inv.f 1 = (termEquiv a b Λ U.e).toModuleIso.inv := rfl

/-- 定理16.9 の `complexIso` の逆写像の次数 2 成分。構成16.8 の面の支持を使う。 -/
theorem complexIso_inv_f_two :
    (complexIso a b Λ U h).inv.f 2 = (termEquiv a b Λ U.f).toModuleIso.inv := rfl

end SHIGURE.Diagnostic.Scalar
