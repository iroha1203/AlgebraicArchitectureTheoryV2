import Formal.SHIGURE.Part5.Transport.MixedApply

/-!
# 命題14.6c　混合比較と生成元

## Implementation notes

係数が 1 の純テンソルを単位の像に読み替える。代数射で与える作用を
明示することで、合成した随伴の両側で同じスカラー倍を使えるようにする。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 混合射に対する比較を、元の生成元に係数 1 を付けた元で計算する。 -/
theorem mixed_apply {F : Models P A ⥤ Models Q B} {G : Models Q B ⥤ Models P A}
    (d : F ⊣ G) (e : right i q b = G)
    (M : Models P A) (s) (x : M.obj.carrier s)
    (y : (F.obj M).obj.carrier (i.onSort s))
    (hy : HEq ((d.unit.app M).hom.onSort s x) y) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((canonical (mixed i q b) d e).hom.app M).hom.onSort (i.onSort s)
      ((1 : B) ⊗ₜ[A] Relative.image i M s x) = y := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  have h := canonical_comp_apply (Relative.adjunction i q A) (adjunction Q q b) d e M s x y hy
  rw [pull_map,pull_map,Relative.unit_apply] at h
  simp only [mixed_eq]
  exact h

/-- 係数を先に拡張する合成随伴の単位。 -/
theorem scalar_first (M : Models P A) (s) (x : M.obj.carrier s) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    (((adjunction P p b).comp (Relative.adjunction i q B)).unit.app M).hom.onSort s x =
      Relative.image i ((coefficientChange P b).obj M) s ((1 : B) ⊗ₜ[A] x) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  rw [Adjunction.comp_unit_app]
  rfl

/-- 混合比較は二つの合成随伴の標準比較である。 -/
theorem delta_eq : delta i p q b = canonical (mixed i q b)
    ((adjunction P p b).comp (Relative.adjunction i q B)) (square i p q b).symm := rfl

/-- 命題14.6c の混合比較は 1 を付ける操作と葉の挿入を交換する。 -/
theorem delta_one (M : Models P A) (s) (x : M.obj.carrier s) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((delta i p q b).hom.app M).hom.onSort (i.onSort s)
      ((1 : B) ⊗ₜ[A] Relative.image i M s x) =
      Relative.image i ((coefficientChange P b).obj M) s ((1 : B) ⊗ₜ[A] x) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  rw [delta_eq]
  exact mixed_apply i q b ((adjunction P p b).comp (Relative.adjunction i q B))
    (square i p q b).symm M s x _ (heq_of_eq (scalar_first i p q b M s x))

end SHIGURE.Transport.Multilinear.Mixed
