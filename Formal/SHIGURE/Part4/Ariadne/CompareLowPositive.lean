import Formal.SHIGURE.Part4.Ariadne.CompareLowData

/-! # Positive-degree cocycle criteria for Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory HomologicalComplex
universe u
variable {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D) (n : ℕ)

/-- For the cochain map of Theorem 11.22, injectivity of `homologyMap` detects
exact cocycles. Degrees one and two give the tests for differences of repairs
and for the original defect, respectively. -/
theorem injective_iff :
    Function.Injective (homologyMap F (n + 1)) ↔
      ∀ z : Cocycles C (n + 1),
        (∃ b : D.X n, D.d n (n + 1) b = F.f (n + 1) z.val) →
          ∃ a : C.X n, C.d n (n + 1) a = z.val := by
  constructor
  · intro h z hz
    apply (project_zero C (n + 1) n rfl z).mp
    apply h
    rw [project_map, map_zero]
    exact (project_zero D (n + 1) n rfl (onCycles F (n + 1) z)).mpr hz
  · intro h x y hxy
    obtain ⟨z, hz⟩ := project_onto C (n + 1) (x - y)
    rw [← sub_eq_zero, ← hz, project_zero C (n + 1) n rfl]
    apply h z
    apply (project_zero D (n + 1) n rfl (onCycles F (n + 1) z)).mp
    rw [← project_map, hz, map_sub, hxy, sub_self]

/-- For the cochain map of Theorem 11.22, surjectivity of `homologyMap`
lifts each target cocycle up to a differential. In degree one the correcting
cochain is the reidentification needed for essential surjectivity. -/
theorem surjective_iff :
    Function.Surjective (homologyMap F (n + 1)) ↔
      ∀ w : Cocycles D (n + 1), ∃ (z : Cocycles C (n + 1)) (b : D.X n),
        w.val = F.f (n + 1) z.val + D.d n (n + 1) b := by
  have lift_iff (z : Cocycles C (n + 1)) (w : Cocycles D (n + 1)) :
      homologyMap F (n + 1) (project C (n + 1) z) = project D (n + 1) w ↔
        ∃ b : D.X n, w.val = F.f (n + 1) z.val + D.d n (n + 1) b := by
    rw [project_map, eq_comm, ← sub_eq_zero, ← map_sub, project_zero D (n + 1) n rfl]
    apply exists_congr
    intro b
    change D.d n (n + 1) b = w.val - F.f (n + 1) z.val ↔ _
    rw [eq_comm, sub_eq_iff_eq_add']
  constructor
  · intro h w
    obtain ⟨x, hx⟩ := h (project D (n + 1) w)
    obtain ⟨z, rfl⟩ := project_onto C (n + 1) x
    exact ⟨z, (lift_iff z w).mp hx⟩
  · intro h y
    obtain ⟨w, rfl⟩ := project_onto D (n + 1) y
    obtain ⟨z, hz⟩ := h w
    exact ⟨project C (n + 1) z, (lift_iff z w).mpr hz⟩

end SHIGURE.Ariadne.Recovery
