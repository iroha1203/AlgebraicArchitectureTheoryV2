import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare

/-!
# 定理16.25　交差上の部分空間 Z の Law 値成分への分解

## Implementation notes

式(16.25a) の右端 Z は粗側の交差上で一次差制限の像と一次比較の核を交わらせる。
余核との同型を経由すると局所比較の逆が必要になるため、交差上の座標射影を直接制限する。
本文の有限直和は座標の積で表せる。以下の積に対する証明は任意の添字で成立する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Global

variable {k I A B C : Type*} {D E F : I → Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C]
    [∀ l, AddCommGroup (D l)] [∀ l, Module k (D l)]
    [∀ l, AddCommGroup (E l)] [∀ l, Module k (E l)]
    [∀ l, AddCommGroup (F l)] [∀ l, Module k (F l)]
    (r : A →ₗ[k] B) (t : B →ₗ[k] C)
    (s : ∀ l, D l →ₗ[k] E l) (u : ∀ l, E l →ₗ[k] F l)
    (π : ∀ l, A →ₗ[k] D l) (σ : ∀ l, B →ₗ[k] E l) (τ : ∀ l, C →ₗ[k] F l)
    (h : ∀ l x, σ l (r x) = s l (π l x))
    (g : ∀ l x, τ l (t x) = u l (σ l x))

/-- 定理16.25 の Z の各成分への射影。一次差制限と射影の可換性 `h` で像を、
交差の一次比較と射影の可換性 `g` で核を各成分へ移す。 -/
def lostMap (l : I) : lost r t →ₗ[k] lost (s l) (u l) :=
  ((σ l).comp (lost r t).subtype).codRestrict (lost (s l) (u l)) fun z => by
    constructor
    · obtain ⟨x, hx⟩ := z.property.1
      exact ⟨π l x, (h l x).symm.trans (congrArg (σ l) hx)⟩
    · change u l (σ l z) = 0
      rw [← g, show t z = 0 from z.property.2, map_zero]

/-- 定理16.25 の `lostMap` の計算補題。二つの可換式の下で交差上の座標を返す。 -/
theorem lostMap_val (l : I) (z : lost r t) :
    (lostMap r t s u π σ τ h g l z).val = σ l z := rfl

/-- 定理16.25 の Z の成分分解。差制限と比較の可換式に加え、Law 値ごとの座標同型から
差制限の始域では全射性、粗側の交差では全単射性、細側の交差では単射性を使う。 -/
theorem lostMap_pi_bijective (ha : Function.Surjective (LinearMap.pi π))
    (hb : Function.Bijective (LinearMap.pi σ)) (hc : Function.Injective (LinearMap.pi τ)) :
    Function.Bijective (LinearMap.pi (lostMap r t s u π σ τ h g)) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply hb.1
    funext l
    exact congrArg Subtype.val (congrFun e l)
  · intro y
    obtain ⟨z, hz⟩ := hb.2 (fun l => (y l).val)
    have hz' (l : I) : σ l z = (y l).val := congrFun hz l
    refine ⟨⟨z, ?_, ?_⟩, funext fun l => Subtype.ext (hz' l)⟩
    · have hy (l : I) : ∃ x, s l x = (y l).val := (y l).property.1
      choose x hx using hy
      obtain ⟨a, ha'⟩ := ha x
      refine ⟨a, hb.1 ?_⟩
      funext l
      rw [LinearMap.pi_apply, LinearMap.pi_apply, h, show π l a = x l from congrFun ha' l,
        hx, hz']
    · change t z = 0
      apply hc
      funext l
      rw [LinearMap.pi_apply, LinearMap.pi_apply, g, hz', map_zero]
      exact (y l).property.2

end SHIGURE.Diagnostic.Gluing.Global
