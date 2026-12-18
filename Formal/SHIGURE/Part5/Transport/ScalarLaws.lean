import Formal.SHIGURE.Part5.Transport.ScalarShape

/-!
# 補題14.6a　単一の可変出力の Law の保存

## Implementation notes

全ての式について、拡張に沿う評価と余単位の自然性を合成して比較する。
出力が一つの sort の場合に限って最後に比較写像を消す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ : Signature.{u}} (B : TensorStructure S σ)

/-- 全てのテンソル式で、入力と出力の比較が式の評価と交換する。 -/
theorem eval_compare {X Y : TensorShape σ.SortType} (p : TensorExpression R σ X Y)
    (x : X.module (restrict R B)) :
    compare R B Y (p.eval (restrict R B) x) =
      (p.mapScalars (algebraMap R S)).eval B (compare R B X x) := by
  rw [compare_apply,compare_apply]
  have h := LinearMap.congr_fun
    ((p.mapScalars (algebraMap R S)).eval_natural (collapse R B))
    (shapeBaseChange (restrict R B) X ((1 : S) ⊗ₜ[R] x))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,eval_mapScalars_eq_extendShapeMap,
    extendShapeMap_unit] at h
  exact h

/-- 入力に比較を入れた等式から制限上の等式を得る。 -/
theorem holds_restrict (l : TensorLaw R σ) (out : ∃ s, l.target = TensorShape.sort s)
    (h : (l.mapScalars (algebraMap R S)).holds B) :
    l.holds (restrict R B) := by
  obtain ⟨X,Y,p,q⟩ := l
  obtain ⟨s,rfl⟩ := out
  change (p.mapScalars (algebraMap R S)).eval B = (q.mapScalars (algebraMap R S)).eval B at h
  change p.eval (restrict R B) = q.eval (restrict R B)
  apply LinearMap.ext
  intro x
  have e := (eval_compare B p x).trans ((LinearMap.congr_fun h _).trans
    (eval_compare B q x).symm)
  rw [compare_sort,compare_sort] at e
  exact e

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
  (single : SingleOutput P) {A C : CommAlgCat.{u} k} (b : A ⟶ C)

include single in
/-- 元の k 係数の式を代数射で読み替えて全必須 Law を検査する。 -/
theorem laws (M : Models P C) :
    letI : Algebra A C := b.hom.toRingHom.toAlgebra
    modelsProperty P A (restrict A M.obj) := by
  letI : Algebra A C := b.hom.toRingHom.toAlgebra
  have e : (algebraMap A C).comp (algebraMap k A) = algebraMap k C :=
    RingHom.ext (fun x => b.hom.commutes x)
  intro l
  apply holds_restrict M.obj ((P.law l).mapScalars (algebraMap k A)) (single l)
  rw [RealizationFamilies.tensorLaw_mapScalars_comp,e]
  exact M.property l

/-- 第7章の Law モデルと全構造保存射に対するスカラー制限関手。 -/
def restriction (single : SingleOutput P) : Models P C ⥤ Models P A := by
  letI : Algebra A C := b.hom.toRingHom.toAlgebra
  exact (modelsProperty P A).lift ((modelsProperty P C).ι ⋙ forgetScalars A P.signature)
    (laws P single b)

/-- 制限関手の対象は各 sort と操作をもとの係数へ制限した構造である。 -/
theorem restriction_obj_obj (M : Models P C) :
    letI : Algebra A C := b.hom.toRingHom.toAlgebra
    ((restriction P b single).obj M).obj = restrict A M.obj := rfl

/-- 制限関手の射は各成分の線形写像のスカラー制限である。 -/
theorem restriction_map_hom {M N : Models P C} (h : M ⟶ N) :
    letI : Algebra A C := b.hom.toRingHom.toAlgebra
    ((restriction P b single).map h).hom = restrictMap A h.hom := rfl

end SHIGURE.Transport.Multilinear
