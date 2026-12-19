import Formal.SHIGURE.Part5.Diagnostics.DeformComp

/-!
# 定理16.22　逆向きを含む有限合成の鎖データ

## Implementation notes

追加の後で別の場所を縮約すると、片側の合成が厳密に恒等であるとは限らない。式(16.22a) の恒等の側にも零のホモトピーを付け、二つの向きで同じ型を使う。
-/

universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type r} [CommRing Λ]

/-- 定理16.22 の二つの鎖写像の往復と恒等の間のホモトピー。 -/
structure RoundTrip (a : Chain K L Λ) (b : Chain L K Λ) where
  /-- 頂点での成分。 -/
  h₀ : (K.V →₀ Λ) →ₗ[Λ] (K.E →₀ Λ)
  /-- 辺での成分。 -/
  h₁ : (K.E →₀ Λ) →ₗ[Λ] (K.F →₀ Λ)
  /-- 頂点での往復の式。 -/
  hom₀ : ∀ x, x - b.v (a.v x) = K.boundary1 Λ (h₀ x)
  /-- 辺での往復の式。 -/
  hom₁ : ∀ x, x - b.e (a.e x) = K.boundary2 Λ (h₁ x) + h₀ (K.boundary1 Λ x)
  /-- 面での往復の式。 -/
  hom₂ : ∀ x, x - b.f (a.f x) = h₁ (K.boundary2 Λ x)

/-- 定理16.22 の向きの混じった列の鎖ホモトピー同値。 -/
structure Both (K L : Cells.{u}) (Λ : Type r) [CommRing Λ] where
  /-- 列の向きの鎖写像。 -/
  hom : Chain K L Λ
  /-- 列を逆にたどる鎖写像。 -/
  inv : Chain L K Λ
  /-- 始点での往復。 -/
  left : RoundTrip hom inv
  /-- 終点での往復。 -/
  right : RoundTrip inv hom

/-- 定理16.22 の強変形収縮から両側のホモトピーを取り出す。 -/
def Strong.both (d : Strong K L Λ) : Both K L Λ where
  hom := d.s
  inv := d.r
  left := {
    h₀ := 0
    h₁ := 0
    hom₀ := fun x => by simp only [d.rs₀,sub_self,LinearMap.zero_apply,map_zero]
    hom₁ := fun x => by simp only [d.rs₁,sub_self,LinearMap.zero_apply,map_zero,add_zero]
    hom₂ := fun x => by simp only [d.rs₂,sub_self,LinearMap.zero_apply] }
  right := ⟨d.h₀,d.h₁,d.hom₀,d.hom₁,d.hom₂⟩

/-- 定理16.22 の収縮を戻す向きに使う。 -/
def Both.symm (d : Both K L Λ) : Both L K Λ :=
  ⟨d.inv,d.hom,d.right,d.left⟩

/-- 定理16.22 で両方向に用いる写像は収縮の s と r である。 -/
theorem Strong.both_maps (d : Strong K L Λ) :
    d.both.hom = d.s ∧ d.both.inv = d.r ∧ d.both.left.h₀ = 0 ∧ d.both.left.h₁ = 0 ∧
    d.both.right.h₀ = d.h₀ ∧ d.both.right.h₁ = d.h₁ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 定理16.22 の逆向きは写像と往復を交換する。 -/
theorem Both.symm_maps (d : Both K L Λ) :
    d.symm.hom = d.inv ∧ d.symm.inv = d.hom ∧ d.symm.left = d.right ∧
      d.symm.right = d.left := ⟨rfl,rfl,rfl,rfl⟩

end SHIGURE.Diagnostic.Deformation
