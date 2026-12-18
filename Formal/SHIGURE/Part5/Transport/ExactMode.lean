import Formal.SHIGURE.Part5.Transport.ExactTransport
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-!
# 定理14.5　設定7.1 の実現方式への適用

## Implementation notes

係数を固定した設定7.1 の理論引き戻しを、原始宣言の対応に制限して使う。
第7章の全体圏で逆の名前対応に沿う標準 Cartesian 射を実際に取り、
その逆射に値の再符号化と Atom の選択を加える。reading の持ち上げや
その普遍性を実現方式の入力に含めない。
-/

open CategoryTheory
open SHIGURE.SemanticChanges
universe u v w
noncomputable section
namespace SHIGURE.Transport.Exact.Mode

variable {I : Type u} {K : I → Type u} {a b : Base K}
  {C : Type v} [Category.{w} C]

/-- 係数を固定した実現の圏から宣言の圏への射影。 -/
abbrev language (R : Display I C) := R.values ⋙ Values.vocabulary I

/-- 元の実現の名前から輸送先の名前への同型。 -/
def names {R : Display I C} (X : Total K R) (e : X.base ≅ b) :
    (language R).obj X.obj ≅ b.lang :=
  (Values.vocabulary I).mapIso X.frame ≪≫ (Base.vocabulary K).mapIso e

/-- 書かれた宣言の同型に沿う再添字づけを、値指定のために読み出す型。 -/
abbrev Reindex (p : C ⥤ Vocabulary I) :=
  ∀ (A : C) (l : Vocabulary I) (d : p.obj A ≅ l),
    Σ B : C, {i : A ≅ B // p.IsHomLift d.hom i.hom}

/-- 逆の名前対応の引き戻しで選んだ対象と同型を、値と事実の輸送に渡す。 -/
def choose {R : Display I C} (r : Reindex (language R)) (X : Total K R) (e : X.base ≅ b) :
    Choice X e := by
  let d := names X e
  obtain ⟨Y,i,hi⟩ := r X.obj b.lang d
  refine ⟨Y,i,IsHomLift.codomain_eq (language R) d.hom i.hom,?_⟩
  have h := (IsHomLift.commSq (language R) d.hom i.hom).w
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

variable (F : TheorySemantics (Vocabulary I))

/-- 設定7.1 の引き戻しから作る再添字づけ。 -/
def reindex : Reindex (Pseudofunctor.CoGrothendieck.forget F) := by
  intro X l d
  let i := totalCartesianIso F d.symm X.fiber
  exact ⟨_,i.symm,IsHomLift.of_fac' _ _ _ rfl rfl
    (by
      change i.inv.base = 𝟙 _ ≫ d.hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact totalCartesianIso_inv_base F d.symm X.fiber)⟩

/-- 実現は逆の名前対応に沿って読み替えた実現そのものである。 -/
theorem reindex_obj (X : TotalCategory F) (l : Vocabulary I) (d : X.base ≅ l) :
    (reindex F X l d).1 =
      ⟨l,(F.map d.inv.op.toLoc).toFunctor.obj X.fiber⟩ := rfl

variable (R : Display I (TotalCategory F))
  (h : language R = Pseudofunctor.CoGrothendieck.forget F)

/-- 宣言を読む関手が設定7.1 の射影であるときの標準射の族。 -/
def standard (h : language R = Pseudofunctor.CoGrothendieck.forget F) (e : a ≅ b) :
    FiberLift (Total.projection K R) e :=
  lifts e fun X => choose (h.symm ▸ reindex F) X.val (atBase e X)

/-- 任意の許可された実現方式での順逆関手による随伴同値。 -/
def transport (h : language R = Pseudofunctor.CoGrothendieck.forget F) (e : a ≅ b) :
    (Total.projection K R).Fiber a ≌ (Total.projection K R).Fiber b :=
  (standard F R h e).equivalence (standard F R h e.symm)

/-- 実現方式にかかわらず全体圏の標準射が強い opcartesian 射となる。 -/
theorem strong (e : a ≅ b) (X : (Total.projection K R).Fiber a) :
    Ariadne.Strong (Total.projection K R) ((standard F R h e).iso X).hom :=
  Ariadne.Strong.iso _ _

end SHIGURE.Transport.Exact.Mode
