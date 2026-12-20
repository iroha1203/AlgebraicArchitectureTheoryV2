import Formal.SHIGURE.Part5.Arithmetic.RepairRead
import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Formal.SHIGURE.Part4.Ariadne.FiberClassesAut
import Formal.SHIGURE.Part4.Ariadne.FiberClassesTorsor

/-!
# 第16章 §16.7・定理16.29　整数核の対が指定する修復のファイバー

## Implementation notes

定理16.29 の次数 2 の核には閉元 `z` と比較後の原始元 `b` がともに残る。
定理11.21 の符号では欠陥は `-z`、目標修復は `b` となる。第一成分の類だけを
取ると指定先が失われるので、両成分を零延長前の座標に戻してから
`Recovery.Fiber` に渡す。比較先で等号を課すと次数 0 の再同定が失われるため、
対象・射の座標をこのファイバー上で計算し、同型類と自己同型群もそこで取る。

比較は定理11.21 の任意の非負次数の複体射である。定理16.29 の核の元を扱う段階では
整数基底や有限自由性を必要としない。微分と比較の照合では `readAt_d` と
`readAt_map` を逆向きに使い、零延長側で計算してから `readAt` を適用する形にそろえる。
座標を選ぶ向きは目的に依存するため、これらの書き換えを simp に登録しない。
-/

open CategoryTheory SHIGURE.Exhaustion SHIGURE.IntegerRegulator.Reflection

universe u
noncomputable section
namespace SHIGURE.Ariadne.Integral
open Recovery

-- 定理16.29 の block と同じ積の整数作用を使う。
attribute [local instance high] Prod.instModule

variable {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D) (p : (block (regrade.map F) 2).ker)

/-- 定理16.29 の核の対から定理11.21 の欠陥を取る。補正の微分は欠陥の負になる。 -/
def blockDefect : C.X 2 := -readAt C 2 p.val.1

/-- 定理11.21 の閉性は定理16.29 の核の第一式から従う。 -/
theorem blockDefect_closed : C.d 2 3 (blockDefect F p) = 0 := by
  have h : (regrade.obj C).d 2 3 p.val.1 = 0 :=
    ((mem_ker_block (regrade.map F) 2 _).mp p.property).1
  rw [blockDefect, map_neg, ← readAt_d]
  exact (congrArg (fun z => -readAt C 3 z) h).trans (by rw [map_zero, neg_zero])

/-- 定理11.21 の指定修復。比較後の方程式は定理16.29 の核の第二式で解消する。 -/
def blockTarget : Object D (F.f 2 (blockDefect F p)) where
  value := readAt D 1 p.val.2
  law := by
    have h : (regrade.map F).f 2 p.val.1 = (regrade.obj D).d 1 2 p.val.2 :=
      ((mem_ker_block (regrade.map F) 2 _).mp p.property).2
    rw [blockDefect, map_neg, neg_neg, ← readAt_d, ← readAt_map]
    exact congrArg (readAt D 2) h.symm

/-- 定理16.29 の第二成分から定理11.21 の指定値を計算する `blockTarget` の補題。 -/
theorem blockTarget_value : (blockTarget F p).value = readAt D 1 p.val.2 := rfl

/-- §16.7 の指定障害の代表。定理16.29 の核の二式から定理11.21 の閉元を作る。 -/
def blockCocycle : Cocycles (Cone.complex F) 1 :=
  Cone.marked F (blockDefect_closed F p) (blockTarget F p)

/-- 定理16.29 の核の対の順序と符号を §16.7 の写像錐で読む `blockCocycle` の補題。 -/
theorem blockCocycle_val : (blockCocycle F p).val =
    (readAt D 1 p.val.2, -readAt C 2 p.val.1) := rfl

/-- §16.7・定理11.21 の存在判定。定理16.29 の核で指定された対の類を用いる。 -/
theorem block_fiber_nonempty_iff :
    Nonempty (Fiber F (blockTarget F p)) ↔ project (Cone.complex F) 1 (blockCocycle F p) = 0 :=
  Recovery.nonempty_iff F (blockTarget F p) (blockDefect_closed F p)

/-- 定理11.21 の対象を定理16.29 の二つの整数座標で記述する同値。
核の対を固定し、比較先の再同定と元の補正を錐の順に取る。 -/
def blockFiberPairs :
    Fiber F (blockTarget F p) ≃
      {q : (regrade.obj D).X 0 × (regrade.obj C).X 1 //
        (regrade.obj C).d 1 2 q.2 = p.val.1 ∧
        p.val.2 = (regrade.map F).f 1 q.2 + (regrade.obj D).d 0 1 q.1} := by
  refine (pairs F (blockTarget F p)).trans (Equiv.subtypeEquiv
    (Equiv.prodCongr (readAt D 0).toEquiv (readAt C 1).toEquiv) ?_).symm
  intro q
  change _ ↔ C.d 1 2 (readAt C 1 q.2) = -blockDefect F p ∧
    (blockTarget F p).value = F.f 1 (readAt C 1 q.2) + D.d 0 1 (readAt D 0 q.1)
  rw [blockTarget_value, blockDefect, neg_neg, ← readAt_d, ← readAt_d, ← readAt_map,
    ← map_add, (readAt C 2).injective.eq_iff, (readAt D 1).injective.eq_iff]
  rfl

/-- §16.7・定理11.21 の非空性を定理16.29 の核の対について整数座標で判定する。
比較先での再同定も未知数に含める。 -/
theorem block_class_zero_iff :
    project (Cone.complex F) 1 (blockCocycle F p) = 0 ↔
      ∃ (a : (regrade.obj C).X 1) (b : (regrade.obj D).X 0),
        (regrade.obj C).d 1 2 a = p.val.1 ∧
        p.val.2 = (regrade.map F).f 1 a + (regrade.obj D).d 0 1 b := by
  rw [← block_fiber_nonempty_iff, (blockFiberPairs F p).nonempty_congr]
  constructor
  · rintro ⟨⟨⟨b, a⟩, h⟩⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨⟨(b, a), h⟩⟩

variable (x y : Fiber F (blockTarget F p))

/-- 定理11.21 の任意の対象の座標。`blockFiberPairs` で比較先の再同定も零延長へ戻す。 -/
theorem blockFiberPairs_val :
    (blockFiberPairs F p x).val =
      ((readAt D 0).symm x.iso.hom.label, (readAt C 1).symm x.fst.value) := rfl

/-- 定理11.21 の射を定理16.29 の比較の整数座標で読む同値。
二対象の間で補正と再同定が同時に変わる条件は三角形の可換性から従う。 -/
def blockFiberLabels :
    (x ⟶ y) ≃ {a : (regrade.obj C).X 0 //
      (blockFiberPairs F p y).val.2 = (blockFiberPairs F p x).val.2 + (regrade.obj C).d 0 1 a ∧
      (blockFiberPairs F p y).val.1 = (blockFiberPairs F p x).val.1 - (regrade.map F).f 0 a} := by
  refine (labels F (blockTarget F p) x y).trans
    (Equiv.subtypeEquiv (readAt C 0).toEquiv ?_).symm
  intro a
  change _ ↔ y.fst.value = x.fst.value + C.d 0 1 (readAt C 0 a) ∧
    y.iso.hom.label = x.iso.hom.label - F.f 0 (readAt C 0 a)
  rw [blockFiberPairs_val, blockFiberPairs_val, ← readAt_d, ← readAt_map]
  apply and_congr
  · rw [← (readAt C 1).injective.eq_iff, map_add,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  · rw [← (readAt D 0).injective.eq_iff, map_sub,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl

/-- 定理11.21 の任意の射について、`blockFiberLabels` で零延長した元のラベルを読む。 -/
theorem blockFiberLabels_read (f : x ⟶ y) :
    readAt C 0 (blockFiberLabels F p x y f).val = f.fst.label :=
  (readAt C 0).apply_symm_apply _

/-- 定理11.21 の合成可能な二射に対し、`blockFiberLabels` の整数ラベルは加法を保つ。 -/
theorem blockFiberLabels_comp {z : Fiber F (blockTarget F p)} (f : x ⟶ y) (g : y ⟶ z) :
    (blockFiberLabels F p x z (f ≫ g)).val =
      (blockFiberLabels F p x y f).val + (blockFiberLabels F p y z g).val := by
  apply (readAt C 0).injective
  rw [map_add, blockFiberLabels_read, blockFiberLabels_read, blockFiberLabels_read]
  exact labels_comp F _ x y f g

/-- §16.7・定理11.21 の同型類の作用。核の指定類の零性からファイバーの非空性を得る。 -/
def blockFiberTorsor (h : project (Cone.complex F) 1 (blockCocycle F p) = 0) :
    AddTorsor ((Cone.complex F).homology 0) (Classes F (blockTarget F p)) :=
  Recovery.torsor F _ ((block_fiber_nonempty_iff F p).mpr h)

/-- 定理11.21 の任意の持ち上げと次数 0 の閉元について、
`blockFiberTorsor` の作用を定理16.29 の両方の整数座標で計算する。 -/
theorem blockFiberTorsor_vadd (c : Cocycles (Cone.complex F) 0) :
    letI := blockFiberTorsor F p ((block_fiber_nonempty_iff F p).mp ⟨x⟩)
    ∃ y : Fiber F (blockTarget F p),
      project (Cone.complex F) 0 c +ᵥ component F (blockTarget F p) x =
        component F (blockTarget F p) y ∧
      (blockFiberPairs F p y).val = (blockFiberPairs F p x).val +
        ((readAt D 0).symm c.val.1, (readAt C 1).symm c.val.2) := by
  refine ⟨addCycle F _ x c, shift_component F _ x c, ?_⟩
  rw [blockFiberPairs_val, blockFiberPairs_val]
  change ((readAt D 0).symm (x.iso.hom.label + c.val.1),
    (readAt C 1).symm (x.fst.value + c.val.2)) = _
  rw [map_add, map_add, Prod.mk_add_mk]

/-- §16.7・定理11.21 の自己同型群。同じ整数核の対に対する任意の持ち上げを取る。 -/
def blockFiberAutEquiv : Aut x ≃* Multiplicative ((Cone.complex F).homology (-1)) :=
  Recovery.autEquiv F (blockTarget F p) x

/-- 定理11.21 の任意の持ち上げで `blockFiberAutEquiv` の逆を計算する。
次数 −1 の閉元を与えると、その類から復元した自己同型の整数ラベルは元の閉元を表す。 -/
theorem blockFiberAutEquiv_symm_label (c : Cocycles (Cone.complex F) (-1)) :
    readAt C 0 (blockFiberLabels F p x x
      ((blockFiberAutEquiv F p x).symm
        (Multiplicative.ofAdd (project (Cone.complex F) (-1) c))).hom).val = c.val := by
  rw [blockFiberLabels_read]
  have h := congrArg Multiplicative.toAdd ((blockFiberAutEquiv F p x).apply_symm_apply
    (Multiplicative.ofAdd (project (Cone.complex F) (-1) c)))
  rw [blockFiberAutEquiv, autEquiv_apply] at h
  exact congrArg Subtype.val (Cone.project_bottom_injective F h)

end SHIGURE.Ariadne.Integral
