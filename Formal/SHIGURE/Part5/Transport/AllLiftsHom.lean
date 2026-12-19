import Formal.SHIGURE.Part5.Transport.AllLifts

/-!
# 第15章 §15.5　全持ち上げの比較射

## Implementation notes

構成15.6 の正規化関手に使う性質は関手性だけなので、任意の関手 `F` で示す。
比較射は矢印圏の同型の部分型で表示し、指定同型を保つ等式をそのまま条件にする。
別の圏構造を定義すると構成8.8 との合成の照合が必要になるため、既存の
2-ファイバーの Hom との同値を与える。離散な一点圏の成分は一意に復元できる。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

universe u v w z
noncomputable section
namespace SHIGURE.Transport.Lifting

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {F : C ⥤ D} {δ : Arrow D} (x y : AllLifts F δ)

/-- §15.5 の比較射の主構成。指定射 `δ` の任意の二つの持ち上げについて、
構成8.8 の射の条件から `θ' 𝒩^→(ζ) = θ` を得る。逆向きは同じ等式で射を作る。 -/
def allLiftsHomEquiv :
    (x ⟶ y) ≃ {ζ : x.fst.of ≅ y.fst.of //
      F.mapArrow.mapIso ζ ≪≫ y.iso.hom.iso = x.iso.hom.iso} where
  toFun f := ⟨f.fst.iso, congrArg CoreHom.iso (endpointFiber_hom_condition _ _ f)⟩
  invFun ζ := endpointFiberHom _ _ ⟨ζ.val⟩ (CoreHom.ext ζ.property)
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

/-- §15.5 の比較射を入力とする `allLiftsHomEquiv` の射影 API。
同値の値を、構成8.8 の第一成分が持つ同型に簡約する。 -/
@[simp] theorem allLiftsHomEquiv_apply_val (f : x ⟶ y) :
    (allLiftsHomEquiv x y f).val = f.fst.iso := rfl

/-- §15.5 の適合条件を満たす同型を入力とする `allLiftsHomEquiv` の逆写像 API。
復元した比較射の第一成分の同型を入力の同型に簡約する。 -/
@[simp] theorem allLiftsHomEquiv_symm_apply_fst_iso
    (ζ : {e : x.fst.of ≅ y.fst.of // F.mapArrow.mapIso e ≪≫ y.iso.hom.iso = x.iso.hom.iso}) :
    ((allLiftsHomEquiv x y).symm ζ).fst.iso = ζ.val := rfl

end SHIGURE.Transport.Lifting
