import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicExtension

/-! # Reading the original constants from the extension -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

/-- The inclusion is injective since the free part of the relations is. -/
theorem mono : Function.Injective (includeInt a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  have h : (m,0) ∈ LinearMap.range (relations a) :=
    (Submodule.Quotient.mk_eq_zero _).mp hm
  obtain ⟨x,hx⟩ := h
  have hx0 : b ℤ x = 0 := congrArg Prod.snd hx
  obtain rfl := injective ℤ (hx0.trans (map_zero _).symm)
  exact (congrArg Prod.fst ((map_zero (relations a)).symm.trans hx)).symm

/-- Precomposing the chosen lift with the relation map recovers
the specified functional on the nose. -/
theorem obstruction (x : F ℤ) :
    sectionMap a (b ℤ x) = includeInt a (evaluate a x) := by
  have h : project a (-evaluate a x,b ℤ x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  rw [project_pair,map_neg,neg_add_eq_zero] at h
  exact h.symm

/-- The original generator relation in the quotient. -/
theorem step (n : ℕ) :
    sectionMap a (e ℤ n) - (2 : ℤ) • sectionMap a (e ℤ (n+1)) = includeInt a (a n) := by
  have h := obstruction a (e ℤ n)
  rw [relation,map_sub,map_smul,evaluate_e] at h
  exact h

end Extension

end SHIGURE.Dyadic
