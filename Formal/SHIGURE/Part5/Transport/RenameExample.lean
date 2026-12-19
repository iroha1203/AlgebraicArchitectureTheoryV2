import Formal.SHIGURE.Part5.Transport.RenameComposition
import Formal.SHIGURE.Part5.Transport.ExactExample

/-!
# 例14.7　二つの異なる入力の名前を交換する

## Implementation notes

同じ量の二つのグラフを一つのモデルで読む。
名前だけを反転し、選択された入力と出力を一緒に運ぶ。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Rename.Pair
open Sample

/-- 同じ量に対して事実を二つ指定する底。 -/
def source : Base (fun _ : Unit => ℤ) where
  lang := { base.lang with Index := Bool, label := fun _ => .quantity () }
  data := data
  fixed _ := rfl

/-- 宣言を保ち二つの入力を用意する。 -/
def realization : Native Unit where
  lang := source.lang
  model := sample.model

/-- 値を固定する同定。 -/
def sameValues : (Values.read Unit).obj realization ≅ (Values.prescribed _).obj source :=
  eqToIso (congrArg (Values.mk source.lang) values_eq)

/-- 同定は名前を変えない。 -/
theorem sameValues_lang :
    sameValues.hom.lang = 𝟙 source.lang := by
  have h (x y : Structure values) (e : x = y) :
      (eqToIso (congrArg (Values.mk source.lang) e)).hom.lang = 𝟙 source.lang := by cases e; rfl
  exact h _ _ values_eq

/-- 両方の入力での量のグラフ。 -/
def entry (v : Bool) : EvaluationAtom observed :=
  .quantity () (Assignment.cons v .empty) v rfl

/-- 同じ宣言でも異なる入力のグラフは区別される。 -/
theorem distinguish : Function.Injective entry := by
  intro x y h
  exact eq_of_heq (EvaluationAtom.quantity.inj h).2.2

/-- 二つの事実を指定した構成14.4 の対象。 -/
def record : Total (fun _ : Unit => ℤ) (native Unit) where
  base := source
  obj := realization
  frame := sameValues
  same := rfl
  fixed := sameValues_lang
  scalar j := by
    have h (x y : Structure values) (e : x = y) (z : x.carrier false) :
        HEq ((eqToIso (congrArg (Values.mk source.lang) e)).hom.w.onSort false z) z := by
      cases e
      exact heq_of_eq (overId_apply (StructureMap.id _) _ z)
    exact ⟨rfl,h _ _ values_eq⟩
  atom := ⟨entry,distinguish⟩
  labelled j := by
    change declaration sameValues.hom.lang _ = _
    rw [sameValues_lang]
    rfl

/-- 二つの名前を交換する全単射。 -/
def swap : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

/-- 真の入力のグラフは偽の名前へ移り、真の名前に残らない。 -/
theorem swaps :
    let t := Native.canonical record (iso source swap)
    facts t.lift (entry true) = t.target.atom false ∧
      facts t.lift (entry true) ≠ t.target.atom true := by
  intro t
  have p := apply_name record swap true
  exact ⟨p,fun h => Bool.false_ne_true (t.target.atom.injective (p.symm.trans h))⟩

end SHIGURE.Transport.Exact.Rename.Pair
