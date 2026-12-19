import Formal.SHIGURE.Part5.Transport.MixedApply

/-!
# 命題14.6c　混合随伴の成分

## Implementation notes

生成元では二つの段階の単位を直接計算できる。逆向きの比較には
自然同型の打ち消しを使い、関手の等式から来る輸送は sort ごとに読む。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q W : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (j : SemanticChanges.TensorTheory.Interpretation Q W)
  (p : SingleOutput P) (q : SingleOutput Q) (w : SingleOutput W) (b : A ⟶ B)

/-- 右随伴の交換は各 sort で元を変えない。 -/
theorem exchange_apply (M : Models Q B) (s) (x : M.obj.carrier (i.onSort s)) :
    ((exchange i p q b).hom.app M).hom.onSort s x = x := by
  rw [exchange_eq,eqToIso.hom,eqToHom_app]
  exact transport (Functor.congr_obj (square i p q b) M) s x x HEq.rfl

/-- 混合随伴の単位は 1 を付けた葉である。 -/
theorem mixed_unit (M : Models P A) (s) (x : M.obj.carrier s) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((mixed i q b).unit.app M).hom.onSort s x =
      (1 : B) ⊗ₜ[A] Relative.image i M s x := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  simp only [mixed_eq]
  rw [Adjunction.comp_unit_app]
  rfl

/-- 混合左随伴は解釈の後に係数を変える。 -/
theorem left_obj (M : Models P A) :
    (left i q b).obj M = (coefficientChange Q b).obj ((Relative.left i q A).obj M) := rfl

/-- 混合左随伴の射への作用。 -/
theorem left_map {M N : Models P A} (f : M ⟶ N) :
    (left i q b).map f = (coefficientChange Q b).map ((Relative.left i q A).map f) := rfl

/-- 混合右随伴は制限の後に引き戻す。 -/
theorem right_obj (M : Models Q B) :
    (right i q b).obj M = (modelPullback i A).obj ((restriction Q b q).obj M) := rfl

/-- 混合右随伴の射への作用。 -/
theorem right_map {M N : Models Q B} (f : M ⟶ N) :
    (right i q b).map f = (modelPullback i A).map ((restriction Q b q).map f) := rfl

/-- 単位の像で計算した同型を元ごとに反転する。 -/
private theorem invert {F H : Models P A ⥤ Models W A} (e : F ≅ H) (M : Models P A) (s)
    (x : (F.obj M).obj.carrier s) (y : (H.obj M).obj.carrier s)
    (h : (e.hom.app M).hom.onSort s x = y) :
    (e.inv.app M).hom.onSort s y = x := by
  subst y
  exact congrArg (fun f => f.hom.onSort s x) (e.hom_inv_id_app M)

/-- 逆の合成比較は直接の葉を入れ子にする。 -/
theorem composite_inv (M : Models P A) (s) (x : M.obj.carrier s) :
    ((composite i j q w A).inv.app M).hom.onSort (j.onSort (i.onSort s))
      (Relative.image (j.comp i) M s x) =
      Relative.image j ((Relative.left i q A).obj M) (i.onSort s) (Relative.image i M s x) := by
  exact invert (composite i j q w A) M (j.onSort (i.onSort s)) _ _
    (composite_apply i j q w M s x)

end SHIGURE.Transport.Multilinear.Mixed
