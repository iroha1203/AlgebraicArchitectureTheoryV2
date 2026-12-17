import Formal.SHIGURE.Part4.Ariadne.PathSeamData

/-! # Rigidity of either edge at empty scope in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- Any two permitted objects in a piece coincide. -/
theorem frozen_eq {U : Closed cells} (a b : Frozen U) : a = b :=
  (frozenUnique U).uniq a |>.trans ((frozenUnique U).uniq b).symm

/-- Fixed endpoints force the middle comparison to be the identity
on either of the two pieces. -/
theorem fixed_middle (i : Bool) (a : LocalRepair diagram ends (part i))
    (f : a ⟶ a) (hw : Vertex.w ∈ (part i).vertices) :
    f.app ⟨.w,hw⟩ = 1 := by
  cases i
  · let e : (part false).edges := ⟨e1,rfl⟩
    have h := f.square e
    rw [f.fixed ((part false).src e) (Or.inl rfl)] at h
    change (show F ≃ᵃ[F] F from arrow (f.app ⟨.w,hw⟩)) * (show F ≃ᵃ[F] F from a.op e1) =
      (show F ≃ᵃ[F] F from a.op e1) * 1 at h
    apply arrow_injective
    change (show F ≃ᵃ[F] F from arrow (f.app ⟨.w,hw⟩)) = 1
    exact mul_right_cancel (h.trans ((mul_one _).trans (one_mul _).symm))
  · let e : (part true).edges := ⟨e2,rfl⟩
    have h := f.square e
    rw [f.fixed ((part true).dst e) (Or.inr rfl)] at h
    change 1 * (show F ≃ᵃ[F] F from a.op e2) =
      (show F ≃ᵃ[F] F from a.op e2) * (show F ≃ᵃ[F] F from arrow (f.app ⟨.w,hw⟩)) at h
    apply arrow_injective
    change (show F ≃ᵃ[F] F from arrow (f.app ⟨.w,hw⟩)) = 1
    exact mul_left_cancel (h.symm.trans ((one_mul _).trans (mul_one _).symm))

/-- Every actual endomorphism on one edge is the identity. -/
theorem edge_id (i : Bool) (a : LocalRepair diagram ends (part i)) (f : a ⟶ a) :
    f = 𝟙 a := by
  apply LocalReident.ext
  rintro ⟨x,h⟩
  cases x
  · exact f.fixed _ (Or.inl rfl)
  · exact fixed_middle i a f h
  · exact f.fixed _ (Or.inr rfl)

/-- Exactly one morphism for any pair of objects in a frozen side. -/
def sideUnique (i : Bool) (a b : Frozen (part i)) : Unique (a ⟶ b) := by
  obtain rfl := frozen_eq a b
  exact ⟨⟨𝟙 a⟩, fun f => (ObjectProperty.ι (frozenAt (part i))).map_injective
    (edge_id i a.obj f.hom)⟩

end SHIGURE.Ariadne.TwoStep
