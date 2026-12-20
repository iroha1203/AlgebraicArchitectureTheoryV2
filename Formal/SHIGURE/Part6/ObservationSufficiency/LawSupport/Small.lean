import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Restriction
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Width
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# 定理20.14　支持の包含も記録する有限幅の一次観測

## Implementation notes

支持部分集合の逆順から矢圏への関手として記録する。矢圏の対象は左右の
一次コホモロジーおよび比較であり、射は包含に沿う二本の制限と可換正方形である。
同型類を取るのは全ての支持に対する関手を作った後なので、異なる範囲の間の
制限との可換性も残る。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r
noncomputable section

/-- 定理20.14 の有限標的で読む k 元以下の支持部分集合。順序は包含。
標的を一般化しても `Set.encard` によって無限の支持は入らない。 -/
abbrev Bounded (U : Type w) (k : ℕ) := {A : Set U // A.encard ≤ k}

/-- 有限標的での `Bounded` の所属条件は自然数の濃度による幅と同値。 -/
theorem bounded_iff_ncard {U : Type w} [Finite U] (A : Set U) (k : ℕ) :
    A.encard ≤ k ↔ A.ncard ≤ k :=
  Set.encard_le_coe_iff_finite_ncard_le.trans (and_iff_right (Set.toFinite A))

namespace Primitive

variable {S : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
  (P : Primitive S T U K M) (Λ : Type r) [Field Λ] (k : ℕ)

/-- 定理20.14 の幅 k の一次比較族。射は支持の包含が誘導する実際の可換正方形。 -/
def small : (Bounded U k)ᵒᵖ ⥤ Arrow (ModuleCat.{max u r} Λ) where
  obj A := Arrow.mk (homologyMap (P.u Λ A.unop.val) 1)
  map {A B} f :=
    let h : B.unop.val ⊆ A.unop.val := leOfHom f.unop
    Arrow.homMk (homologyMap (restriction P.right_mono Λ h) 1)
      (homologyMap (restriction P.left_mono Λ (Set.preimage_mono (f := P.ρ) h)) 1)
      (P.one_restriction Λ h).symm
  map_id A := by
    apply Arrow.hom_ext
    · change homologyMap (restriction P.right_mono Λ (Set.Subset.refl A.unop.val)) 1 = _
      rw [restriction_refl, homologyMap_id]
      rfl
    · change homologyMap
        (restriction P.left_mono Λ (Set.Subset.refl (P.ρ ⁻¹' A.unop.val))) 1 = _
      rw [restriction_refl, homologyMap_id]
      rfl
  map_comp {A B D} f g := by
    have h : B.unop.val ⊆ A.unop.val := leOfHom f.unop
    have j : D.unop.val ⊆ B.unop.val := leOfHom g.unop
    apply Arrow.hom_ext
    · change homologyMap (restriction P.right_mono Λ (j.trans h)) 1 = _
      rw [restriction_comp, homologyMap_comp]
      rfl
    · change homologyMap (restriction P.left_mono Λ
        ((Set.preimage_mono (f := P.ρ) j).trans (Set.preimage_mono h))) 1 = _
      rw [restriction_comp, homologyMap_comp]
      rfl

/-- 定理20.14 の幅 k の観測値。指定比較族全体が自然同型なら同じ観測値とする。 -/
def observation :
    Quotient (isIsomorphicSetoid ((Bounded U k)ᵒᵖ ⥤ Arrow (ModuleCat.{max u r} Λ))) :=
  Quotient.mk _ (P.small Λ k)

/-- 同じ観測値を持つ条件は二つの矢圏値関手の自然同型の存在。 -/
theorem observation_eq_iff {S' : Type s} {T' : Type v} {K' M' : Cells.{u}}
    (Q : Primitive S' T' U K' M') :
    P.observation Λ k = Q.observation Λ k ↔ Nonempty (P.small Λ k ≅ Q.small Λ k) :=
  Quotient.eq

end Primitive

/-- 零空間の二表示の唯一の線形同型を、定理20.14 の比較族の構成に使う。 -/
def zeroIso {Λ : Type r} [Field Λ] {X Y : ModuleCat.{u} Λ}
    (hx : Subsingleton X) (hy : Subsingleton Y) : X ≅ Y where
  hom := 0
  inv := 0
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => hx.elim _ _)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => hy.elim _ _)

/-- 定理20.14 の両端の一次コホモロジーが零なら、当該の比較は矢圏で同型。 -/
def zeroArrowIso {Λ : Type r} [Field Λ] {f g : Arrow (ModuleCat.{u} Λ)}
    (hf : Subsingleton f.left) (hf' : Subsingleton f.right)
    (hg : Subsingleton g.left) (hg' : Subsingleton g.right) : f ≅ g :=
  Arrow.isoMk (zeroIso hf hg) (zeroIso hf' hg')
    (ModuleCat.hom_ext (LinearMap.ext fun _ => hg'.elim _ _))

end
end SHIGURE.LawSupport
