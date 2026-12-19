import Formal.SHIGURE.Part5.Transport.MixedRenameSquare
import Formal.SHIGURE.Part5.Transport.MixedCoordinates

/-!
# 命題14.6c　完全な名前対応での座標の選択

## Implementation notes

構成14.4 の許可圏で可逆な名前の対応を、第7章の理論の同型に送る。
これで再添字づけに必要な両側の等式が得られる。さらに任意の座標について、
木の商と座標表示の混合比較の間の可換図式を示す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

open Exact.TensorTest

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
    (v : SemanticChanges.TensorTheory.Interpretation Q P)
    {A B : CommAlgCat.{u} k} (b : A ⟶ B)
    (Y : Models P A → Q.signature.SortType → ModuleCat.{u} A)
    (t : ∀ (M : Models P A) s, M.obj.carrier (v.onSort s) ≃ₗ[A] Y M s)
    (Z : Models P B → Q.signature.SortType → ModuleCat.{u} B)
    (u : ∀ (M : Models P B) s, M.obj.carrier (v.onSort s) ≃ₗ[B] Z M s)

variable (i : SemanticChanges.TensorTheory.Interpretation P Q)
    (l : i.arrow ≫ v.arrow = 𝟙 P) (r : v.arrow ≫ i.arrow = 𝟙 Q)
    (p : SingleOutput P) (q : SingleOutput Q)

/-- 木の商と指定した座標の間で、係数変更の正方形を比較する。 -/
theorem coordinate_delta :
    Functor.isoWhiskerRight (reindex i v l r A q) (coefficientChange Q b) ≪≫
      Functor.isoWhiskerRight (coordinates v Y t) (coefficientChange Q b) ≪≫
      coordinateSquare v b Y t Z u =
    delta i p q b ≪≫ Functor.isoWhiskerLeft (coefficientChange P b) (reindex i v l r B q) ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (coordinates v Z u) := by
  rw [coordinateSquare_eq]
  rw [← Iso.trans_assoc (Functor.isoWhiskerRight (coordinates v Y t) _),
    Iso.self_symm_id,Iso.refl_trans,← Iso.trans_assoc,reindex_delta,Iso.trans_assoc]

universe j h

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
    (a : J ⥤ Exact.Base K) (L : ∀ x, Equations k (a.obj x).lang.P.signature)
    (d : Permitted a L) {x y : J} (e : x ≅ y)

/-- 構成14.4 の完全な名前対応に対する逆向きの翻訳は、実際に理論射の逆を与える。 -/
theorem names_cancel :
    (named a L d e.hom).arrow ≫ (named a L d e.inv).arrow = 𝟙 (L x).presentation :=
  ((theories a L d).mapIso e).hom_inv_id

/-- 許可圏の完全な名前対応では、逆方向に再添字づけて木の商を計算できる。 -/
def names_iso (A : CommAlgCat.{u} k) (q : SingleOutput (L y).presentation) :
    Relative.left (named a L d e.hom) q A ≅ modelPullback (named a L d e.inv) A :=
  reindex _ _ (names_cancel a L d e) (names_cancel a L d e.symm) A q

/-- 完全な名前対応では、標準座標の係数変更との交換が第7章の厳密な等式になる。 -/
theorem names_delta (p : SingleOutput (L x).presentation) (q : SingleOutput (L y).presentation) :
    Functor.isoWhiskerRight (names_iso a L d e A q) (coefficientChange (L y).presentation b) ≪≫
      eqToIso (model_coefficient_square (named a L d e.inv) b) =
    delta (named a L d e.hom) p q b ≪≫
      Functor.isoWhiskerLeft (coefficientChange (L x).presentation b) (names_iso a L d e B q) :=
  reindex_delta _ _ (names_cancel a L d e) (names_cancel a L d e.symm) p q b

end SHIGURE.Transport.Multilinear.Mixed
