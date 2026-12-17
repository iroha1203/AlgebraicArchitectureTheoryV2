import Formal.SHIGURE.Part4.Ariadne.FreezeSupportKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Single-edge tests for frozen support in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- For the finite presentation of Setting 11.1, the singleton projections
of a scoped correction sum to the original correction in (11.4). -/
theorem sum_retain_singleton [Fintype (Edge V)] (x : L.C1 R T) :
    (∑ e : Edge V, retain L R T {e} x) = x := by
  apply Subtype.ext
  funext f
  let ev : L.C1 R T →+ R.A f.2.1 :=
    AddMonoidHom.mk' (fun y => y.val f) (fun _ _ => rfl)
  change ev (∑ e : Edge V, retain L R T {e} x) = x.val f
  rw [map_sum, Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
  · simp [ev, retain_apply]
  · intro e _ he
    simp [ev, retain_apply, Ne.symm he]

/-- Theorem 11.23 for the finite presentation of Setting 11.1.
An additive functional annihilates the smaller scope exactly when its
component on every edge outside the frozen set vanishes. -/
theorem annihilates_allowed_iff_singleton [Finite (Edge V)]
    {A : Type*} [AddCommGroup A] (χ : L.C1 R T →+ A) :
    (∀ x ∈ allowed L R i, χ x = 0) ↔
      ∀ e ∉ frozen L S T, ∀ x, χ (retain L R T {e} x) = 0 := by
  constructor
  · intro h e he x
    apply h
    rw [← retain_zero L R i]
    apply Subtype.ext
    funext f
    by_cases hf : f = e
    · subst f
      simp [retain_apply, he]
    simp [retain_apply, hf]
  · intro h x hx
    letI := Fintype.ofFinite (Edge V)
    rw [← sum_retain_singleton L R x, map_sum]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ frozen L S T
    · have hx' := congrFun (congrArg Subtype.val ((retain_zero L R i x).mpr hx)) e
      have hxe : x.val e = 0 := by simpa [retain_apply, he] using hx'
      have hz : retain L R T {e} x = 0 := by
        apply Subtype.ext
        funext f
        by_cases hf : f = e
        · subst f
          simp [retain_apply, hxe]
        simp [retain_apply, hf]
      rw [hz, map_zero]
    exact h e he x

end SHIGURE.Ariadne.Freeze
