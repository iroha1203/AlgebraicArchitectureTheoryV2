import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates
import Formal.SHIGURE.Part4.Ariadne.SpaceGlobal

/-! # Relative differentials in Theorem 11.13

Read the kernels of restriction of Construction 11.2 in the input
vector space. The three array maps then compute the global linear
maps used in Theorem 11.7, including their values on fixed cells.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (K : Cells.{w,t,r,s} V) (P : Closed K)

/-- In each degree of (11.3), reading the labels preserves and
reflects the condition of vanishing on the fixed cells. -/
theorem arrays_fixed_iff {J : Type*} (tgt : J → V) (F : Set J)
    (a : ∀ j : J, (selection L R).A (tgt j)) :
    a ∈ Space.ambient k (fun j => (selection L R).A (tgt j)) F ↔
      ∀ j ∈ F, arrays L R tgt a j = 0 := by
  change Piece.cut (fun j => (selection L R).A (tgt j)) F a = 0 ↔ _
  constructor
  · intro h j hj
    have ha : a j = 0 := congrFun h ⟨j, hj⟩
    rw [arrays_apply, ha, map_zero]
  · intro h
    funext j
    change a j.val = 0
    apply (label L R (tgt j.val)).injective
    rw [map_zero]
    exact h j.val j.property

/-- The relative vertex map of (11.3) acts by the same translation
as the array map on vertex labels vanishing on the fixed part. -/
theorem diff0_relative (a : Space.G0 k P (selection L R)) :
    diff0 L R (arrays L R id a.val) =
      arrays L R (fun e : Edge V => e.2.1) (Space.globalD0 k (scalar L R) P a).val :=
  diff0_arrays L R a.val

/-- The face values from the arrays give the relative linear part
of the global repair equation in Theorem 11.7. -/
theorem diff1_relative (a : Space.G1 k P (selection L R)) :
    diff1 L R K (arrays L R (fun e : Edge V => e.2.1) a.val) =
      arrays L R K.tgt (Space.globalD1 k (scalar L R) P a).val :=
  diff1_arrays L R K a.val

/-- Script comparison in (11.3) on relative face labels agrees
with the global map on the kernel of restriction. -/
theorem diff2_relative (a : Space.G2 k P (selection L R)) :
    diff2 L R K (arrays L R K.tgt a.val) =
      arrays L R K.finish (Space.globalD2 k (scalar L R) P a).val :=
  diff2_arrays L R K a.val

/-- Relative vertex changes in (11.3) leave each fixed edge unchanged. -/
theorem diff0_fixed (a : Space.G0 k P (selection L R)) :
    ∀ e ∈ P.edges, diff0 L R (arrays L R id a.val) e = 0 := by
  rw [diff0_relative L R K P a]
  exact (arrays_fixed_iff L R (fun e : Edge V => e.2.1) P.edges _).mp
    (Space.globalD0 k (scalar L R) P a).property

/-- The linear change in the defect in (11.3) vanishes on fixed faces. -/
theorem diff1_fixed (a : Space.G1 k P (selection L R)) :
    ∀ f ∈ P.faces, diff1 L R K (arrays L R (fun e : Edge V => e.2.1) a.val) f = 0 := by
  rw [diff1_relative L R K P a]
  exact (arrays_fixed_iff L R K.tgt P.faces _).mp (Space.globalD1 k (scalar L R) P a).property

/-- The script difference in (11.3) vanishes on fixed three-cells. -/
theorem diff2_fixed (a : Space.G2 k P (selection L R)) :
    ∀ g ∈ P.triples, diff2 L R K (arrays L R K.tgt a.val) g = 0 := by
  rw [diff2_relative L R K P a]
  exact (arrays_fixed_iff L R K.finish P.triples _).mp
    (Space.globalD2 k (scalar L R) P a).property

end SHIGURE.Ariadne.AffineTower
