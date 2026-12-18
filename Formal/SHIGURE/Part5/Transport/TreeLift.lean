import Formal.SHIGURE.Part5.Transport.TreeModel

/-!
# 構成14.6b　引き戻しへの射の延長

## Implementation notes

各生成元の指定された像を用いて評価する。全ての関係元が核に入ることは、
目標モデルの Law と元の線形写像の操作保存から直接示す。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (A : Models P R)

variable {B : Models Q R} (h : A ⟶ (modelPullback i R).obj B)

/-- 引き戻しへの射を、対応する全ての葉で読む。 -/
def values (t) (x : leaves i A t) : B.obj.carrier t := by
  obtain ⟨⟨s,rfl⟩,a⟩ := x
  exact h.hom.onSort s a

/-- 生成元の値を自由構造から目標モデルへの射に延長する。 -/
def evaluate : raw i A ⟶ B.obj :=
  Tree.evaluate B.obj (values i A h)

/-- 生成元を評価すると元の射の値を返す。 -/
theorem eval_gen (s) (x : A.obj.carrier s) :
    (evaluate i A h).onSort (i.onSort s) (gen i A s x) = h.hom.onSort s x :=
  Tree.evaluate_generator B.obj (values i A h) _ ⟨⟨s,rfl⟩,x⟩

/-- 目標モデルでの評価の核は、指定した全ての関係元を含む。 -/
theorem vanishes (t) :
    ∀ ⦃x⦄, Relation i A t x → x ∈ LinearMap.ker ((evaluate i A h).onSort t) := by
  intro x e
  rw [LinearMap.mem_ker]
  cases e with
  | law l p q eq x =>
    have b := B.property l
    rw [eq] at b
    change p.eval B.obj = q.eval B.obj at b
    rw [map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun (p.eval_natural (evaluate i A h)) x).trans
      ((LinearMap.congr_fun b _).trans
        (LinearMap.congr_fun (q.eval_natural (evaluate i A h)) x).symm)
  | zero s => rw [eval_gen,map_zero]
  | add s x y =>
    rw [map_sub,map_sub,eval_gen,eval_gen,eval_gen,map_add]
    exact sub_eq_zero.mpr (add_sub_cancel_left _ _)
  | smul s r x =>
    rw [map_sub,map_smul,eval_gen,eval_gen,map_smul,sub_eq_zero]
  | total f x =>
    rw [map_sub,sub_eq_zero,eval_gen,h.hom.preservesTotal]
    refine Eq.trans ?_ (((reduct i R).map (evaluate i A h)).preservesTotal f
      (fun j => gen i A j.1 (x j))).symm
    exact congrArg (((modelPullback i R).obj B).obj.total f)
      (funext fun j => (eval_gen i A h j.1 (x j)).symm)
  | quantity q x =>
    rw [map_sub,sub_eq_zero,eval_gen,h.hom.preservesQuantity]
    refine Eq.trans ?_ (((reduct i R).map (evaluate i A h)).preservesQuantity q
      (fun j => gen i A j.1 (x j))).symm
    exact congrArg (((modelPullback i R).obj B).obj.quantity q)
      (funext fun j => (eval_gen i A h j.1 (x j)).symm)

/-- 目標モデルへの射を商上に得る。 -/
def lift (single : SingleOutput Q) : model i A single ⟶ B :=
  ObjectProperty.homMk (factor (evaluate i A h) (vanishes i A h))

/-- 生成元の剰余類の像に関する計算則。 -/
theorem lift_image (single : SingleOutput Q) (s) (x : A.obj.carrier s) :
    (lift i A h single).hom.onSort (i.onSort s) (image i A s x) = h.hom.onSort s x :=
  eval_gen i A h s x

end SHIGURE.Transport.Multilinear.Relative
