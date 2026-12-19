import Formal.SHIGURE.Part5.Transport.MixedUnit

/-!
# 命題14.6c　係数変更の比較と左随伴の一意性

## Implementation notes

第7章の比較を混合比較の整合性に使うため、補題14.6a の単位を保つことから
自然同型そのものを同定する。単位の像では純テンソルの係数が 1 になるため、
任意のテンソルを純テンソルの和に分解する必要がない。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
  (p : SingleOutput P)

/-- 命題14.6c の係数変更の合成比較。単一出力の理論と任意の二つの代数射について、
第7章の塔の比較は合成随伴から得る標準比較に一致する。 -/
theorem scalar_comp {A B C : CommAlgCat.{u} k} (b : A ⟶ B) (c : B ⟶ C) :
    modelScalarTower P b c =
      canonical ((adjunction P p b).comp (adjunction P p c))
        (adjunction P p (b ≫ c)) (restriction_comp p b c) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  letI : Algebra B C := c.hom.toRingHom.toAlgebra
  letI : Algebra A C := (b ≫ c).hom.toRingHom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply canonical_ext
  intro M
  rw [Adjunction.comp_unit_app]
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  funext s
  apply LinearMap.ext
  intro x
  have h := (scalarTower_tmul (k := A) (1 : C) (1 : B) x).trans
    (congrArg (fun r : C => r ⊗ₜ[A] x) (one_smul B (1 : C)))
  exact h.trans (transport
    (Functor.congr_obj (restriction_comp p b c).symm ((coefficientChange P (b ≫ c)).obj M))
    s _ _ (heq_of_eq (unit_apply P p (b ≫ c) M s x))).symm

/-- 命題14.6c の係数変更の単位比較。単一出力の理論の各係数環で、
第7章の単位比較は恒等随伴への標準比較に一致する。 -/
theorem scalar_id (A : CommAlgCat.{u} k) :
    modelScalarUnit P A =
      canonical (adjunction P p (𝟙 A)) Adjunction.id (restriction_id p A) := by
  apply canonical_ext
  intro M
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  funext s
  apply LinearMap.ext
  intro x
  have h := (scalarUnit_tmul (1 : A) x).trans (one_smul A x)
  exact h.trans (transport (Functor.congr_obj (restriction_id p A).symm M) s x x HEq.rfl).symm

end SHIGURE.Transport.Multilinear.Mixed
