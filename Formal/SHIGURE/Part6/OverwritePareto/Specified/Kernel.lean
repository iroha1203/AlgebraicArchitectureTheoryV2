import Formal.SHIGURE.Part6.OverwritePareto.Network.System
import Formal.SHIGURE.Part6.OverwritePareto.Network.Translation
import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts

/-! # The two output relations for a prescribed overwrite

## Implementation notes

The observation of a point of the translate is still a reading of its
original parameter. In (21.21) the reference solution may occur anywhere
in that translate. Its primitive face laws already force the equality
of path linear parts, so the reference solution needs no separate
alignment hypothesis. We keep the concrete values and failure symbol
of (21.4), and use a quotient only for the Boolean decision.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))

/-- API for Theorem 21.28. A successful physical substitution supplies
a soluble point of (21.20) on the very same family of inputs. -/
theorem overwrite_solvable_of_laws {U : Set P} (h : ∃ x : U, ∃ a, D.Laws K a x.val) :
    ∃ x : U, (D.overwriteSystem K).Solvable x.val := by
  obtain ⟨x, a, ha⟩ := h
  exact ⟨x, (D.overwrite_solvable_iff K (D.alignment_of_laws K a x.val ha) x.val).mpr ⟨a, ha⟩⟩

variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
  {I : Type*} [AddCommGroup I] [Module R I] (O : P →ₗ[R] I)

include sol in
/-- Theorem 21.28, equation (21.21). An arbitrary linear observation
must determine an evaluated array of written values or failure. -/
theorem overwrite_kernel :
    Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val)
      (fun x => (D.overwriteSystem K).Valid x.val) ↔
      N ⊓ O.ker ≤ (D.overwriteB K).ker := by
  obtain ⟨_, hx⟩ := D.overwrite_solvable_of_laws K sol
  exact (D.overwriteSystem K).numerical_kernel (translate N v₀) O hx

include sol in
/-- Decision counterpart of (21.21) using Theorems 21.4 and 21.23.
Only this output allows changes of right hand side in the written image. -/
theorem overwrite_decision_kernel :
    Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val)
      (fun x => (D.overwriteSystem K).Decision x.val) ↔
      (N ⊓ O.ker).map (D.overwriteB K) ≤ (D.overwriteD K).range := by
  obtain ⟨_, hx⟩ := D.overwrite_solvable_of_laws K sol
  refine ((D.overwriteSystem K).decision_kernel (translate N v₀) O hx).trans ?_
  rw [Submodule.map_le_iff_le_comap]
  exact ⟨fun h n hn => ((D.overwriteSystem K).direction_eq_zero n).mp (h hn),
    fun h n hn => ((D.overwriteSystem K).direction_eq_zero n).mpr (h hn)⟩

variable {J : Type*} {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
  (q : ∀ j, P →ₗ[R] Y j)

include sol in
/-- Equation (21.21) for any set of questions, with the same product
of replies used by the static and adaptive procedures. -/
theorem overwrite_selects_iff (S : Set J) :
    Selects (observe (ask {v | v - v₀ ∈ N} q) S) (fun x => (D.overwriteSystem K).Valid x.val) ↔
      N ⊓ (measurement q S).ker ≤ (D.overwriteB K).ker :=
  D.overwrite_kernel K N v₀ sol (measurement q S)

section Integer
variable {P : Type*} [AddCommGroup P] {A : Type*} [AddCommGroup A]
  (D : Primitives ℤ P A W) (N : AddSubgroup P) (v₀ : P)
  {G : Type*} [AddCommGroup G] (O : P →+ G)

/-- Theorem 21.28 over the integers with every additive observation
of Setting 21.22, including the residue readings of Theorem 21.23. -/
theorem overwrite_integer_kernel
    (h : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val) :
    Selects (fun x : {v : P | v - v₀ ∈ N} => O x.val)
      (fun x => (D.overwriteSystem K).Valid x.val) ↔
      N ⊓ O.ker ≤ (D.overwriteB K).toAddMonoidHom.ker :=
  D.overwrite_kernel K N.toIntSubmodule v₀ h O.toIntLinearMap

end Integer

end SHIGURE.Ariadne.Network.Primitives
