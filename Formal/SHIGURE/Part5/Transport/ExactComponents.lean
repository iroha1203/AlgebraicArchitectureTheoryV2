import Formal.SHIGURE.Part5.Transport.ExactBase

/-!
# 構成14.4　完全な対応の各成分

## Implementation notes

完全な底射とその逆対応を底圏の同型として扱う。値 sort が異なるときも
要素を直接比較できるよう、sort と元を対にしてから各成分へ制限する。
-/

open CategoryTheory
universe u
namespace SHIGURE.Transport.Exact.Base

variable {I : Type u} {K : I → Type u} {a b c : Base K}

/-- 値 sort とその元を組にする。 -/
abbrev Point (a : Base K) := Σ s, a.data.carrier s

/-- 値写像の全体。 -/
def point (f : a ⟶ b) : Point a → Point b :=
  fun x => ⟨f.lang.values.onSort x.1, f.w.onSort x.1 x.2⟩

/-- 恒等射は各元を保つ。 -/
theorem point_id (x : Point a) : point (𝟙 a) x = x := by
  rcases x with ⟨s,x⟩
  exact Sigma.ext rfl (heq_of_eq (overId_apply (StructureMap.id a.data) s x))

/-- 値写像全体での合成。 -/
theorem point_comp (f : a ⟶ b) (g : b ⟶ c) (x : Point a) :
    point (f ≫ g) x = point g (point f x) :=
  Sigma.ext rfl (heq_of_eq (comp_apply f g x.1 x.2))

/-- 完全な底射の順逆の値写像。 -/
def pointEquiv (e : a ≅ b) : Point a ≃ Point b where
  toFun := point e.hom
  invFun := point e.inv
  left_inv x := by rw [← point_comp, e.hom_inv_id, point_id]
  right_inv y := by rw [← point_comp, e.inv_hom_id, point_id]

/-- 完全な底射は各値 sort 上で全単射である。 -/
theorem value_bijective (e : a ≅ b) (s : a.lang.V.SortType) :
    Function.Bijective (e.hom.w.onSort s) := by
  constructor
  · intro x y h
    exact eq_of_heq (Sigma.mk.inj ((pointEquiv e).injective
      (show point e.hom ⟨s,x⟩ = point e.hom ⟨s,y⟩ from Sigma.ext rfl (heq_of_eq h)))).2
  · intro y
    obtain ⟨⟨t,x⟩,h⟩ := (pointEquiv e).surjective ⟨e.hom.lang.values.onSort s,y⟩
    have ht : e.hom.lang.values.onSort t = e.hom.lang.values.onSort s := congrArg Sigma.fst h
    have hi : ∀ z, e.inv.lang.values.onSort (e.hom.lang.values.onSort z) = z :=
      fun z => congrArg (fun f : a ⟶ a => f.lang.values.onSort z) e.hom_inv_id
    have ts := (hi t).symm.trans ((congrArg e.inv.lang.values.onSort ht).trans (hi s))
    subst t
    exact ⟨x, eq_of_heq (Sigma.mk.inj h).2⟩

end SHIGURE.Transport.Exact.Base
