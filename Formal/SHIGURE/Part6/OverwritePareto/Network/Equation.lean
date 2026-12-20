import Formal.SHIGURE.Part6.OverwritePareto.Network.Paths
import Formal.SHIGURE.Part6.OverwritePareto.Network.Input

/-! # The three block formulas of (21.19)

## Implementation notes

The written columns are indexed directly by the finite subtype.
Expanding the complementary projection as a filtered sum keeps the
sign of each retained face block explicit. These formulas are independent
of any choice of bases for the common module.
-/

namespace SHIGURE.Ariadne.Overwrite
universe u i v
variable (R : Type u) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {E : Type i} [DecidableEq E] (K : Finset E)

/-- A single written coefficient appears at its original edge name. -/
theorem written_single (e : ↥K) (a : A) :
    written R A K (Pi.single e a) = Pi.single e.val a := by
  funext j
  by_cases hj : j = e.val
  · subst j
    rw [written_mem R K _ e.val e.property, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    by_cases h : j ∈ K
    · rw [written_mem R K _ j h, Pi.single_eq_of_ne (show (⟨j,h⟩ : ↥K) ≠ e from
        fun he => hj (congrArg Subtype.val he))]
    · exact written_out R K _ j h

end SHIGURE.Ariadne.Overwrite

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- The first line of (21.19), as equality of linear blocks. -/
theorem overwriteD_single (e : ↥K) (f : W.F) (a : A) :
    D.overwriteD K (Pi.single e a) f = D.H f e.val a := by
  rw [D.overwriteD_apply, written_single, D.H_apply]

/-- The full matrix action in the first line of (21.19). -/
theorem overwriteD_sum (a : ↥K → A) (f : W.F) :
    D.overwriteD K a f = ∑ e : ↥K, D.H f e.val (a e) := by
  have decomp : (∑ e, Pi.single e (a e)) = a := Finset.univ_sum_single _
  conv_lhs => rw [← decomp, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => D.overwriteD_single K e f (a e)

variable [Fintype (Edge V)]

/-- The complementary action has a summand exactly for each untouched edge. -/
theorem retained_sum (t : Edge V → A) (f : W.F) :
    faceMap D.M W (retained R A K t) f =
      ∑ e ∈ Finset.univ.filter (fun e => e ∉ K), D.H f e (t e) := by
  rw [D.faceMap_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ K
  · rw [retained_mem R K _ e he, map_zero, if_neg (not_not.mpr he)]
  · rw [retained_out R K _ e he, if_pos he]

/-- The second line of (21.19), including all specified comparison constants. -/
theorem overwriteBase_sum (f : W.F) :
    D.overwriteBase K f =
      -D.c₀ f - ∑ e ∈ Finset.univ.filter (fun e => e ∉ K), D.H f e (D.t₀ e) := by
  rw [D.overwriteBase_eq, Pi.sub_apply, Pi.neg_apply, D.retained_sum]

/-- The last line of (21.19), including the original face input coefficients. -/
theorem overwriteB_sum (v : P) (f : W.F) :
    D.overwriteB K v f =
      -D.C v f - ∑ e ∈ Finset.univ.filter (fun e => e ∉ K), D.H f e (D.T v e) := by
  rw [D.overwriteB_apply, Pi.sub_apply, Pi.neg_apply, D.retained_sum]

end SHIGURE.Ariadne.Network.Primitives
