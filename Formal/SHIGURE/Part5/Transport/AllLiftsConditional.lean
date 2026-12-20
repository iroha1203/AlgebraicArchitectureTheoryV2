import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber
import Formal.SHIGURE.Part5.Transport.AllLiftsHom
import Formal.SHIGURE.Part5.Transport.SolutionFiber

/-!
# 第15章 §15.5　固定図式と評価条件を課した全持ち上げ

## Implementation notes

構成15.6 の正規化の `AllLifts` から図式を取り出す関手を `X` とする。
定義8.11 の固定図式への自然同型を `EndpointFiber` に記録してから、
構成8.8 の式 (8.1) を `Solution.Fiber` で適用する。この順序であれば
評価が固定同定に依存できる。任意の離散値の評価関手は `Solution.Formula.leaf` で使える。
変更の集合に条件を課す方法では指定同型と比較射を失うため、二つの引き戻しの
第一射影で元の持ち上げに戻る。離散値側での射の一意な復元には
第8章の `evaluatedHomEquiv` を使う。
-/

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v w z i j e
noncomputable section
namespace SHIGURE.Transport.Lifting

open Normalization

variable {C : Type u} [Category.{v} C] {δ : Arrow (Arrow (Karoubi C))}
    {K : Type w} [Category.{z} K] {A : Type i} [Category.{j} A] {E : Type e}
    (X : AllLifts (Marked.normalize C) δ ⥤ (K ⥤ A)) (d : K ⥤ A)
    (t : Solution.Formula (EndpointFiber X d) E) (V : Set E)
    (x : AllLifts (Marked.normalize C) δ) (α : X.obj x ≅ d)
    (h : t.eval (endpointFiberObj X d x α) ∈ V)

/-- §15.5 の条件付き持ち上げの構成。指定射の持ち上げに、定義8.11 の固定同定
と式 (8.1) の評価条件を与える。記録と値の射影は入力とその評価に簡約する。 -/
@[simps! fst_fst fst_iso snd_as_coe]
def conditionalLift : Solution.Fiber t V :=
  conditionalFiberObj X d t.evaluation V x α ⟨_, h⟩ rfl

/-- §15.5 の `conditionalLift` の変更の可逆性を元の変更の可逆性に簡約する。
定義8.11 の同定と式 (8.1) の条件を加えても非可逆な変更を保持する。 -/
theorem conditionalLift_isIso_iff :
    IsIso (conditionalLift X d t V x α h).fst.fst.fst.of.hom ↔ IsIso x.fst.of.hom :=
  Iff.rfl

/-- §15.5 の条件付き記録から式 (8.1) の値を読む API。
離散圏の同型から、固定同定込みの評価が記録された許容値に等しいことを得る。 -/
theorem conditionalLift_value (r : Solution.Fiber t V) :
    t.eval r.fst = r.snd.as.val :=
  Discrete.eq_of_hom r.iso.hom

/-- §15.5 の対象の特徴付け。指定射の持ち上げと定義8.11 の同定をともに
指定すると、その記録を持つ解の存在条件は式 (8.1) の評価条件に一致する。 -/
theorem exists_conditionalLift_iff :
    (∃ r : Solution.Fiber t V, r.fst = endpointFiberObj X d x α) ↔
      t.eval (endpointFiberObj X d x α) ∈ V := by
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, conditionalLift_value X d t V r]
    exact r.snd.as.property
  · intro hv
    exact ⟨conditionalLift X d t V x α hv, rfl⟩

variable (r s : Solution.Fiber t V)

/-- §15.5 の比較射の特徴付け。二つの条件付き持ち上げの間で、
式 (8.2) を各頂点で満たす元の比較射はすべて一意に復元できる。
式 (8.1) の評価値側の射は `evaluatedHomEquiv` から得る。 -/
def conditionalLiftHomEquiv :
    (r ⟶ s) ≃ {f : r.fst.fst ⟶ s.fst.fst //
      ∀ k, (X.map f).app k ≫ s.fst.iso.hom.app k = r.fst.iso.hom.app k} where
  toFun f := ⟨f.fst.fst, fun k =>
    NatTrans.congr_app (endpointFiber_hom_condition X d f.fst) k⟩
  invFun f := evaluatedHomEquiv t.evaluation V r s
    (endpointFiberHom X d f.val (NatTrans.ext (funext f.property)))
  left_inv _ := CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

/-- §15.5 の `conditionalLiftHomEquiv` の射影 API。式 (8.1) の比較射から
取り出した元の比較を、二つの引き戻しの第一成分に簡約する。 -/
@[simp] theorem conditionalLiftHomEquiv_apply_val (f : r ⟶ s) :
    (conditionalLiftHomEquiv X d t V r s f).val = f.fst.fst := rfl

/-- §15.5 の `conditionalLiftHomEquiv` の復元 API。式 (8.2) に適合する
比較から復元した射の第一成分を入力の比較に簡約する。 -/
@[simp] theorem conditionalLiftHomEquiv_symm_apply_fst_fst
    (f : {g : r.fst.fst ⟶ s.fst.fst //
      ∀ k, (X.map g).app k ≫ s.fst.iso.hom.app k = r.fst.iso.hom.app k}) :
    ((conditionalLiftHomEquiv X d t V r s).symm f).fst.fst = f.val := rfl

/-- §15.5 の比較射が保つ三つのデータ。任意の条件付き比較から、正規化後の
指定同型の保存、式 (8.2) の固定同定の保存、式 (8.1) の許容値の一致を得る。 -/
theorem conditionalLift_comparison (f : r ⟶ s) :
    (Marked.normalize C).mapArrow.mapIso f.fst.fst.fst.iso ≪≫ s.fst.fst.iso.hom.iso =
      r.fst.fst.iso.hom.iso ∧
    X.map f.fst.fst ≫ s.fst.iso.hom = r.fst.iso.hom ∧ r.snd.as = s.snd.as :=
  ⟨(allLiftsHomEquiv r.fst.fst s.fst.fst f.fst.fst).property,
    conditionalFiber_comparison X d t.evaluation V f⟩

end SHIGURE.Transport.Lifting
