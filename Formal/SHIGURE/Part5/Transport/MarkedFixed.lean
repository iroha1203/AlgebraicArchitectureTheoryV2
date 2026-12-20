import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part5.Transport.MarkedImage
import Formal.SHIGURE.Part5.Transport.SolutionFixed
import Formal.SHIGURE.Part5.Transport.SolutionFiber

/-!
# 構成15.6　固定図式の各辺の正規化と定理14.10 による評価条件の輸送

## Implementation notes

定義8.11 の図式は頂点に冪等射付き対象を置く。各辺はこれで比較となり、
自然変換の隣り合う二成分がその辺での可換な変更の対になる。
辺ごとに独立の変更を与えると、共有する頂点で成分の一致を別に要する。
そこで `mapArrowFunctor` により図式の自然変換から各辺の正方形を取り出す。

記録は図式圏の core に取り、制限の後に `Core.inclusion` で固定自明化を
自然同型として読む。これで定理14.10 の図式の輸送を直接使える。
図式の各辺に可逆性を課すと定義8.11 の非可逆な辺を扱えない。
-/

open CategoryTheory CategoryTheory.Functor
open SHIGURE.ConstrainedChanges SHIGURE.Transport.Solution

noncomputable section
namespace SHIGURE.Transport.Normalization.Marked

variable {J K C : Type*} [Category J] [Category K] [Category C]
    (ι : K ⥤ J) (d : K ⥤ Marked C)

/-- 定義8.11 の固定部分への制限。設定14.9(2) の図式を記録から取り出す。 -/
abbrev restrictDiagram {A : Type*} [Category A] : Core (J ⥤ A) ⥤ (K ⥤ A) :=
  diagramRestriction ι ⋙ Core.inclusion _

/-- 定義8.11 の補完を構成8.8 の固定同定付き記録として読む関手。
射の条件は式(8.2) で解消する。射影は元の補完の記録・同定・射に簡約する。 -/
@[simps! obj_fst obj_iso map_fst]
def fixedRecords : DiagramCompletion ι d ⥤ EndpointFiber (restrictDiagram ι) d where
  obj x := endpointFiberObj _ _ x.fst (ConstrainedChanges.fixedIdentification ι d x)
  map f := endpointFiberHom _ _ f.fst (congrArg Iso.hom (diagramCompletion_comparison ι d f))
  map_id _ := Limits.CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Limits.CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- 構成15.6 の固定図式への適用。設定14.9(2) の比較は、図式の制限と
各頂点での正規化が可換なので恒等同型に取れる。 -/
def normalizeFixed : EndpointFiber (restrictDiagram ι) d ⥤
    EndpointFiber (restrictDiagram ι) (d ⋙ observe C) :=
  fixedDiagramMap ((whiskeringRight J _ _).obj (observe C)).core (observe C) (Iso.refl _) d

/-- 構成15.6 の固定自明化の成分。定理14.10 の同定の像を
各頂点で元の同定の圧縮に簡約する。 -/
@[simp] theorem normalizeFixed_hom_app (x : EndpointFiber (restrictDiagram ι) d) (k : K) :
    ((normalizeFixed ι d).obj x).iso.hom.app k = compress (x.iso.hom.app k) := by
  have h := fixedDiagramMap_hom_app (X := restrictDiagram ι) (X' := restrictDiagram ι)
    ((whiskeringRight J _ _).obj (observe C)).core (observe C) (Iso.refl _) d x k
  exact h.trans (Category.id_comp _)

/-- 構成15.6 の主張。定義8.11 の固定自明化が各辺に与える正方形は、
両端の変更の対に正規化関手を適用した正方形になる。 -/
theorem normalizeFixed_edge (x : DiagramCompletion ι d) {k l : K} (g : k ⟶ l) :
    ((mapArrowFunctor K _).map
      ((normalizeFixed ι d).obj ((fixedRecords ι d).obj x)).iso.hom).app (Arrow.mk g) =
    (normalize C).map
      (((mapArrowFunctor K _).map (ConstrainedChanges.fixedIdentification ι d x).hom).app
        (Arrow.mk g)) :=
  Arrow.hom_ext _ _ (normalizeFixed_hom_app ι d _ k) (normalizeFixed_hom_app ι d _ l)

/-- 構成15.6 の射への作用。定義8.11 の補完の比較射が各辺に与える
可換な変更の対も、同じ正規化関手により運ばれる。 -/
theorem normalizeFixed_map_edge {x y : DiagramCompletion ι d} (f : x ⟶ y)
    {i j : J} (g : i ⟶ j) :
    ((mapArrowFunctor J _).map
      ((fixedRecords ι d ⋙ normalizeFixed ι d).map f).fst.iso.hom).app (Arrow.mk g) =
    (normalize C).map (((mapArrowFunctor J _).map f.fst.iso.hom).app (Arrow.mk g)) :=
  Arrow.hom_ext _ _ rfl rfl

/-- 構成15.6 の正規化は固定自明化を保つ。定義8.11 の式(8.2) を
定理14.10 の輸送後に各頂点で読み、元の自明化の圧縮と同定する。 -/
theorem normalizeFixed_naturality {x y : EndpointFiber (restrictDiagram ι) d}
    (f : x ⟶ y) (k : K) :
    ((normalizeFixed ι d).map f).fst.iso.hom.app (ι.obj k) ≫
      ((normalizeFixed ι d).obj y).iso.hom.app k = compress (x.iso.hom.app k) := by
  have h := endpointFiber_hom_condition _ _ ((normalizeFixed ι d).map f)
  exact (NatTrans.congr_app h k).trans (normalizeFixed_hom_app ι d x k)

variable {E E' : Type*}
    {t : Solution.Formula (EndpointFiber (restrictDiagram ι) d) E}
    {t' : Solution.Formula (EndpointFiber (restrictDiagram ι) (d ⋙ observe C)) E'}
    {q : E → E'} {V : Set E} {V' : Set E'}
    (h : Solution.Formula.Respects (normalizeFixed ι d) t t' q) (v : Set.MapsTo q V V')

/-- 構成15.6 の正規化を定理14.10 で条件付き解族に制限する。
設定14.9(3) の葉と演算の可換性および許容値の保存を用いる。 -/
def normalizeSolutions : Solution.Fiber t V ⥤ Solution.Fiber t' V' :=
  Solution.transport (P := restrictDiagram ι) (P' := restrictDiagram ι)
    (a := d) (a' := d ⋙ observe C) (L := ((whiskeringRight J _ _).obj (observe C)).core)
    (B := (whiskeringRight K _ _).obj (observe C)) (e := Iso.refl _) (δ := Iso.refl _)
    (j := q) h v

/-- 構成15.6 と定理14.10 の対象への作用。設定14.9(3) のもと、
固定自明化を含む記録の像は `normalizeFixed` の像に簡約する。 -/
@[simp] theorem normalizeSolutions_fixed (x : Solution.Fiber t V) :
    ((normalizeSolutions ι d h v).obj x).fst = (normalizeFixed ι d).obj x.fst := rfl

/-- 構成15.6 と定理14.10 の評価輸送式。設定14.9(3) の原始的な可換式と
許容値の保存から、指定した自明化に依存しうる式の値と所属条件を得る。 -/
theorem normalizeSolutions_eval (x : Solution.Fiber t V) :
    t'.eval ((normalizeSolutions ι d h v).obj x).fst = q (t.eval x.fst) ∧
    t'.eval ((normalizeSolutions ι d h v).obj x).fst ∈ V' := by
  rw [normalizeSolutions_fixed, h.eval_map]
  have hx : t.eval x.fst = x.snd.as.val := Discrete.eq_of_hom x.iso.hom
  exact ⟨rfl, v (hx.symm ▸ x.snd.as.property)⟩

/-- 構成15.6 と定理14.10 の射への作用。設定14.9(3) のもと、各頂点で
比較射の成分を圧縮しても式(8.2) が成立し、解の評価値も一致する。 -/
theorem normalizeSolutions_map {x y : Solution.Fiber t V} (f : x ⟶ y) (k : K) :
    (((normalizeSolutions ι d h v).map f).fst.fst.iso.hom.app (ι.obj k) =
      compress (f.fst.fst.iso.hom.app (ι.obj k))) ∧
    ((normalizeSolutions ι d h v).map f).fst.fst.iso.hom.app (ι.obj k) ≫
      ((normalizeSolutions ι d h v).obj y).fst.iso.hom.app k =
      compress (x.fst.iso.hom.app k) ∧
    ((normalizeSolutions ι d h v).obj x).snd.as = ((normalizeSolutions ι d h v).obj y).snd.as := by
  exact ⟨rfl, normalizeFixed_naturality ι d f.fst k,
    Discrete.eq_of_hom ((normalizeSolutions ι d h v).map f).snd⟩

end SHIGURE.Transport.Normalization.Marked
