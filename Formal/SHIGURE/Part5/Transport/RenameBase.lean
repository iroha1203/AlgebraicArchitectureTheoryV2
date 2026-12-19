import Formal.SHIGURE.Part5.Transport.ExactTransport

/-!
# 例14.7　指定した Atom の名前の全単射

## Implementation notes

同じ宣言でも入力の異なる事実は別の名前を持てる。ここでは
指定事実の添字に与えた任意の全単射を構成14.4の底の同型へ持ち上げる。
宣言自体も動かす場合は構成14.4の任意の底の同型を使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Rename

variable {I : Type u} {K : I → Type u} {J : Type u} (a : Base K) (e : a.lang.Index ≃ J)

/-- 名前の集合だけを全単射で置き換える。 -/
def renamed : Base K where
  lang := { a.lang with Index := J, label := a.lang.label ∘ e.symm }
  data := a.data
  fixed := a.fixed

/-- 各 Atom の名前を変え、元と同じ宣言を保持する。 -/
def forward : a ⟶ renamed a e where
  lang := { Vocabulary.identity a.lang with
    index := e
    label := fun j => (Vocabulary.rename_id _).trans
      (congrArg a.lang.label (e.symm_apply_apply j)).symm }
  w := (𝟙 a : a ⟶ a).w
  scalar := (𝟙 a : a ⟶ a).scalar

/-- 新しい名前を元に戻す。 -/
def backward : renamed a e ⟶ a where
  lang := { Vocabulary.identity a.lang with
    index := e.symm
    label := fun j => Vocabulary.rename_id (a.lang.label (e.symm j)) }
  w := (𝟙 a : a ⟶ a).w
  scalar := (𝟙 a : a ⟶ a).scalar

/-- 宣言の対応は四つの名前写像で決まる。 -/
private theorem same {a b : Vocabulary I} {f g : a ⟶ b}
    (s : f.names = g.names) (v : f.values = g.values) (l : f.laws = g.laws)
    (t : ∀ i, f.index i = g.index i) : f = g := by
  cases f
  cases g
  congr
  first | exact s | exact v | exact l | exact funext t

/-- 指定事実の名前替えの完全対応。 -/
def iso : a ≅ renamed a e where
  hom := forward a e
  inv := backward a e
  hom_inv_id := by
    refine Base.Hom.ext (same rfl rfl rfl e.symm_apply_apply) ?_
    intro s x
    rw [Base.comp_apply]
    change HEq ((overId (StructureMap.id a.data)).onSort s
      ((overId (StructureMap.id a.data)).onSort s x)) ((overId (StructureMap.id a.data)).onSort s x)
    simp only [overId_apply]
    rfl
  inv_hom_id := by
    refine Base.Hom.ext (same rfl rfl rfl e.apply_symm_apply) ?_
    intro s x
    rw [Base.comp_apply]
    change HEq ((overId (StructureMap.id a.data)).onSort s
      ((overId (StructureMap.id a.data)).onSort s x)) ((overId (StructureMap.id a.data)).onSort s x)
    simp only [overId_apply]
    rfl

/-- 新しい名前は与えられた全単射の値である。 -/
theorem iso_index (i : a.lang.Index) : (iso a e).hom.lang.index i = e i := rfl

end SHIGURE.Transport.Exact.Rename
