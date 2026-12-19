import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare

/-!
# 定理16.25　Law 値成分への分解と核・余核

## Implementation notes

式(16.25a) の各項を同じ成分射影で比較する。有限直和を座標の積で表すと、
核の元と余核の代表元を `kerMap_val`, `quotMap_mk` で追える。
基底や余核の線形切断を選ぶ必要がなく、この積についての議論は任意の添字で成立する。
-/

namespace SHIGURE.Diagnostic.Gluing.Global

variable {k I A B : Type*} {C D : I → Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [∀ l, AddCommGroup (C l)] [∀ l, Module k (C l)]
    [∀ l, AddCommGroup (D l)] [∀ l, Module k (D l)]
    (f : A →ₗ[k] B) (g : ∀ l, C l →ₗ[k] D l)
    (π : ∀ l, A →ₗ[k] C l) (σ : ∀ l, B →ₗ[k] D l)
    (h : ∀ l x, σ l (f x) = g l (π l x))
    (ha : Function.Bijective (LinearMap.pi π)) (hb : Function.Bijective (LinearMap.pi σ))

include ha hb in
/-- 定理16.25 の核の成分分解を与える `kerMap` の補題。
始域と終域の座標同型および射影との可換性から、各成分の核の元を一意に戻す。 -/
theorem kerMap_pi_bijective :
    Function.Bijective (LinearMap.pi fun l => kerMap f (g l) (π l) (σ l) (h l)) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply ha.1
    funext l
    exact congrArg Subtype.val (congrFun e l)
  · intro y
    obtain ⟨x, hx⟩ := ha.2 (fun l => (y l).val)
    have hx' (l : I) : π l x = (y l).val := congrFun hx l
    have hx0 : f x = 0 := by
      apply hb.1
      funext l
      rw [LinearMap.pi_apply, LinearMap.pi_apply, h, hx', map_zero]
      exact (y l).property
    exact ⟨⟨x, hx0⟩, funext fun l => Subtype.ext (hx' l)⟩

include ha hb in
/-- 定理16.25 の余核の成分分解を与える `quotMap` の補題。
始域と終域の座標同型および射影との可換性を用い、像への所属を成分ごとに判定する。 -/
theorem quotMap_pi_bijective :
    Function.Bijective (LinearMap.pi fun l => quotMap f (g l) (π l) (σ l) (h l)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective f.range z
    have hy (l : I) : ∃ x, g l x = σ l y := by
      have e := congrFun hz l
      rw [LinearMap.pi_apply, quotMap_mk, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at e
      exact e
    choose u hu using hy
    obtain ⟨x, hx⟩ := ha.2 u
    refine (Submodule.Quotient.mk_eq_zero f.range).mpr ⟨x, hb.1 ?_⟩
    funext l
    rw [LinearMap.pi_apply, LinearMap.pi_apply, h, show π l x = u l from congrFun hx l, hu]
  · intro z
    choose y hy using fun l => Submodule.Quotient.mk_surjective (g l).range (z l)
    obtain ⟨x, hx⟩ := hb.2 y
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    funext l
    rw [LinearMap.pi_apply, quotMap_mk, show σ l x = y l from congrFun hx l]
    exact hy l

include h ha hb in
/-- 定理16.25 で局所比較の同型性を各 Law 値成分に移す補題。
両側の座標同型と比較の可換性から、全体の同型性と全成分の同型性が同値になる。 -/
theorem bijective_iff_pi : Function.Bijective f ↔ ∀ l, Function.Bijective (g l) := by
  have comm : (LinearMap.pi σ) ∘ f = Pi.map (fun l => ⇑(g l)) ∘ (LinearMap.pi π) :=
    funext fun x => funext fun l => h l x
  rw [← hb.of_comp_iff' f, comm, Function.Bijective.of_comp_iff _ ha]
  constructor
  · intro e l
    refine ⟨Pi.map_injective.mp e.1 l, ?_⟩
    intro y
    obtain ⟨z, hz⟩ := (Function.surjective_eval (β := D) l).comp e.2 y
    exact ⟨z l, hz⟩
  · exact Function.Bijective.piMap

end SHIGURE.Diagnostic.Gluing.Global
