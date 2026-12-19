import Formal.SHIGURE.Part5.Transport.TagChange
import Formal.SHIGURE.Part5.Transport.Normalize
import Mathlib.SetTheory.Cardinal.Finite

/-!
# 例15.13　意味圏の有限モデルと各成分での像

## Implementation notes

状態と操作を原始署名で読み、可逆な変更に定理15.4 を適用する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Tag

open Normalization

/-- 例15.13 の頂点は二つ。 -/
theorem card_vertices : Nat.card (model.obj.carrier false) = 2 := by
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- 例15.13 の矢は八つ。 -/
theorem card_edges : Nat.card (model.obj.carrier true) = 8 := by
  change Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, ZMod.card]

/-- 例15.13 の始点操作は第1射影。 -/
theorem source (x : Edge) :
    model.obj.total false (Assignment.cons x .empty) = x.1 := rfl

/-- 例15.13 の終点操作は第2射影。 -/
theorem target (x : Edge) :
    model.obj.total true (Assignment.cons x .empty) = x.2.1 := rfl

/-- 例15.13 の定数観測の値。 -/
theorem observe_apply (s : Bool) (x : model.obj.carrier s) : observation s x = () := rfl

/-- 例15.13 のタグ交換は意味圏の自己同型の順射。 -/
theorem swap_hom : swap.hom = h := rfl

/-- 例15.13 のタグ交換では、定理15.4 の像の同型の順射は変更後に正規化した射となる。 -/
theorem normalized_swap : (imageIso swap d d_idem).hom.f = h ≫ d := rfl

end SHIGURE.Transport.Tag
