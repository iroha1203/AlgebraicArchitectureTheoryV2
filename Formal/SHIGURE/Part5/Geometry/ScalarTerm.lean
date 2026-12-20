import Formal.SHIGURE.Part5.Geometry.ScalarReindex
import Formal.SHIGURE.Part5.Geometry.RootValueSystem
import Formal.SHIGURE.Part5.Geometry.EtaleAdditive

/-!
# 定理16.9　各次数の根の直和とラベルごとの関数加群

## Implementation notes

構成16.8 の有限直和を積の普遍性で関数の族に移し、`reindex` に沿って並べ替える。
mathlib の `ModuleCat.biproductIsoPi` は添字を `Type 0` に取る。ここではセルと式の
添字を元の宇宙に保ち、同じ極限錐 `ModuleCat.HasLimit.productLimitCone` を用いる。
茎の係数の `ULift` を外すと、定義16.1 の可視セル上の関数に直接作用できる。
-/

open CategoryTheory CategoryTheory.Limits
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {S L A Ω : Type u} [CommRing A] [Field Ω] (a : L → S → A) (b : A →+* Ω)
    (Λ : Type u) [CommRing Λ] [Finite S]

/-- 構成16.8 の一次因子を使う定理16.9 の値の族。有限支持の包含は整除を与える。 -/
abbrev valuesFun :=
  RootFamily.valueSystem (RootFamily.product (RootFamily.linear a))
    (RootFamily.product_dvd (RootFamily.linear a)) b Λ

/-- 定理16.9 の直和の射影をまとめる。構成16.8 のセルと式の有限性を用いる。 -/
private def sumEquiv {J : Type u} [Finite J] (F : J → ModuleCat.{u+1} Λ) :
    (⨁ F : ModuleCat.{u+1} Λ) ≃ₗ[Λ] (∀ j, F j) :=
  (IsLimit.conePointUniqueUpToIso (biproduct.isLimit F)
    (ModuleCat.HasLimit.productLimitCone.{u, u+1, u} F).isLimit).toLinearEquiv

/-- 定理16.9 の `sumEquiv` の逆写像は、有限直和の各射影で指定成分を復元する。 -/
private theorem proj_sumEquiv_symm {J : Type u} [Finite J] (F : J → ModuleCat.{u+1} Λ)
    (x : ∀ j, F j) (j : J) :
    biproduct.π F j ((sumEquiv Λ F).symm x) = x j :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (IsLimit.conePointUniqueUpToIso_inv_comp (biproduct.isLimit F)
      (ModuleCat.HasLimit.productLimitCone.{u, u+1, u} F).isLimit ⟨j⟩)) x

variable {I : Type u} (C : I → Set S)

/-- 定理16.9 の可視セルの型。定義16.1 の各次数の支持に対する可視性を使う。 -/
abbrev VisibleIndex (w : Label (data (evalAt a b)).value) :=
  {i : I // ∃ s ∈ C i, s ∈ labelSet (data (evalAt a b)).value id Function.surjective_id w}

variable [Finite L] [Finite I]

/-- 定理16.9 の各次数の線形同型。構成16.8 の有限性と定義16.1 の係数環を使う。 -/
def termEquiv :
    (CellSheaf.term (valuesFun a b Λ) C : ModuleCat.{u+1} Λ) ≃ₗ[Λ]
      (∀ w : Label (data (evalAt a b)).value, VisibleIndex a b C w → Λ) :=
  sumEquiv Λ (CellSheaf.entries (valuesFun a b Λ) C) ≪≫ₗ
    (LinearEquiv.piCurry Λ (fun (j : I × L)
      (_ : values (RootFamily.product (RootFamily.linear a) j.2 (C j.1)) b) => ULift.{u+1} Λ)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft Λ (ULift.{u+1} Λ) (reindex a b C).symm ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => (ULift.moduleEquiv : ULift.{u+1} Λ ≃ₗ[Λ] Λ)) ≪≫ₗ
    LinearEquiv.piCurry Λ (fun w (_ : VisibleIndex a b C w) => Λ)

/-- 定理16.9 の `termEquiv` の計算規則。構成16.8 の射影を可視な値で評価する。 -/
theorem termEquiv_apply (x : (CellSheaf.term (valuesFun a b Λ) C : ModuleCat.{u+1} Λ))
    (w : Label (data (evalAt a b)).value) (i : VisibleIndex a b C w) :
    termEquiv a b Λ C x w i =
      (CellSheaf.proj (valuesFun a b Λ) C i.val w.1 x
        ⟨w.2.val.down, (mem_root_iff_visible a b w _).mpr i.property⟩).down := rfl

/-- 定理16.9 の逆写像の計算規則。構成16.8 の射影で対応するラベルの値を取り出す。 -/
theorem proj_termEquiv_symm_apply
    (y : ∀ w : Label (data (evalAt a b)).value, VisibleIndex a b C w → Λ)
    (i : I) (l : L) (z : values (RootFamily.product (RootFamily.linear a) l (C i)) b) :
    CellSheaf.proj (valuesFun a b Λ) C i l ((termEquiv a b Λ C).symm y) z =
      let p := reindex a b C ⟨(i,l), z⟩
      ULift.up (y p.1 p.2) := by
  let p := fun j : I × L => fun r : values (RootFamily.product (RootFamily.linear a) j.2 (C j.1)) b =>
    let q := reindex a b C ⟨j, r⟩
    ULift.up.{u+1} (y q.1 q.2)
  exact congrFun (proj_sumEquiv_symm Λ (CellSheaf.entries (valuesFun a b Λ) C) p (i,l)) z

end SHIGURE.Diagnostic.Scalar
