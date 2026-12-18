import Formal.SHIGURE.Part5.Transport.TreeRelations
import Formal.SHIGURE.Part5.Transport.TreeSurjection
import Formal.SHIGURE.Part5.Transport.ScalarRestriction

/-!
# 構成14.6b　目標理論の商モデル

## Implementation notes

出力を一つの sort として書き直した Law について、その関係元は商射の核に入る。
全ての入力を商射に沿って持ち上げることで、自由構造では成立しない Law も
商では成立する。源の表示の Law の出力にはこの段階では制限を使わない。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (A : Models P R)

omit [CommRing R] in
/-- 単一出力の Law を対応する二式によって書き表す。 -/
private theorem decompose {σ : Signature.{u}} (l : TensorLaw R σ)
    (h : ∃ t, l.target = TensorShape.sort t) :
    ∃ (t : σ.SortType) (X : TensorShape σ.SortType)
      (p q : TensorExpression R σ X (.sort t)), l = equation p q := by
  obtain ⟨X,Y,p,q⟩ := l
  obtain ⟨s,rfl⟩ := h
  exact ⟨s,X,p,q,rfl⟩

/-- 商で目標理論の各 Law を検証する。 -/
theorem satisfies (single : SingleOutput Q) :
    modelsProperty Q R (quotient (closed i A)) := by
  intro l
  obtain ⟨t,X,p,q,e⟩ := decompose ((Q.law l).mapScalars (algebraMap k R)) (single l)
  rw [e]
  apply holds_of_surjective (project (closed i A)) (project_surjective _)
  intro x
  have z := kills i A (.law l p q e x)
  rw [map_sub,sub_eq_zero] at z
  exact z

/-- 構成14.6b の左随伴の対象。 -/
def model (single : SingleOutput Q) : Models Q R :=
  ⟨quotient (closed i A),satisfies i A single⟩

/-- 商における生成元の像。 -/
def image (s) (x : A.obj.carrier s) : (quotient (closed i A)).carrier (i.onSort s) :=
  (project (closed i A)).onSort _ (gen i A s x)

/-- 線形性の関係によって商を取ったので、生成元への写像は線形になる。 -/
def insert (s) : A.obj.carrier s →ₗ[R] (quotient (closed i A)).carrier (i.onSort s) where
  toFun := image i A s
  map_add' x y := by
    have h := kills i A (.add s x y)
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add'] at h
    exact h
  map_smul' r x := by
    have h := kills i A (.smul s r x)
    rw [map_sub,map_smul,sub_eq_zero] at h
    exact h

/-- 解釈した各操作の保存は翻訳関係と商射の自然性から従う。 -/
def unitHom : A.obj ⟶ (reduct i R).obj (quotient (closed i A)) where
  onSort := insert i A
  preservesTotal f x := by
    have h := kills i A (.total f x)
    rw [map_sub,sub_eq_zero] at h
    exact h.trans (((reduct i R).map (project (closed i A))).preservesTotal f
      (fun j => gen i A j.1 (x j)))
  preservesQuantity q x := by
    have h := kills i A (.quantity q x)
    rw [map_sub,sub_eq_zero] at h
    exact h.trans (((reduct i R).map (project (closed i A))).preservesQuantity q
      (fun j => gen i A j.1 (x j)))

/-- 生成元への写像を第7章のモデルの射にしたもの。 -/
def unit (single : SingleOutput Q) : A ⟶ (modelPullback i R).obj (model i A single) :=
  ObjectProperty.homMk (unitHom i A)

/-- 単位の各成分は葉の剰余類を返す。 -/
theorem unit_image (single : SingleOutput Q) (s) (x : A.obj.carrier s) :
    (unit i A single).hom.onSort s x = image i A s x := rfl

end SHIGURE.Transport.Multilinear.Relative
