import Formal.SHIGURE.Part6.OverwritePareto.Network.Replacement

/-! # Effective input operators for Construction 21.27

## Implementation notes

Compose the linear map already computed from primitive path products in
Construction 21.1 with the two complementary maps on edge arrays. This
constructs the entire equation over a commutative ring. In particular,
its input operator omits a translation coefficient exactly when the
specified set overwrites that edge.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- The columns of the chosen concrete values in (21.19). -/
def overwriteD : (↥K → A) →ₗ[R] (W.F → A) :=
  (faceMap D.M W).comp (written R A K)

/-- The signed right hand side at the origin in (21.19). -/
def overwriteBase : W.F → A :=
  -D.c₀ - faceMap D.M W (retained R A K D.t₀)

/-- The effective linear input term in (21.19), keeping all comparison
coefficients and only untouched edge coefficients. -/
def overwriteB : P →ₗ[R] (W.F → A) :=
  -D.C - (faceMap D.M W).comp ((retained R A K).comp D.T)

/-- The action on written values inserts them at their original edge names. -/
theorem overwriteD_apply (a : ↥K → A) :
    D.overwriteD K a = faceMap D.M W (written R A K a) := rfl

/-- The constant term includes only retained edge translations. -/
theorem overwriteBase_eq :
    D.overwriteBase K = -D.c₀ - faceMap D.M W (retained R A K D.t₀) := rfl

/-- Evaluate the effective input operator without reference to the numerical output. -/
theorem overwriteB_apply (v : P) :
    D.overwriteB K v = -(D.C v) - faceMap D.M W (retained R A K (D.T v)) := rfl

/-- Construction 21.27. The calculated arrays sum to the discrepancy
of the actual replacement on every named face. -/
theorem defect_overwrite (a : ↥K → A) (v : P) :
    signedDefect D.M W (D.shiftsAfter K a v) (D.comparisons v) =
      D.overwriteD K a - (D.overwriteBase K + D.overwriteB K v) := by
  rw [D.shiftsAfter_affine, D.overwriteD_apply, D.overwriteBase_eq, D.overwriteB_apply]
  change D.c₀ + D.C v + faceMap D.M W
    (written R A K a + (retained R A K D.t₀ + retained R A K (D.T v))) = _
  rw [map_add, map_add]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  rw [add_left_comm (D.c₀ + D.C v) (faceMap D.M W (written R A K a)),
    add_add_add_comm D.c₀ (D.C v)]

/-- The direction term is zero when comparison coefficients and the
coefficients on every retained edge vanish along that direction. -/
theorem overwriteB_eq_zero (n : P) (hc : D.C n = 0)
    (ht : ∀ e ∉ K, D.T n e = 0) : D.overwriteB K n = 0 := by
  have h : retained R A K (D.T n) = 0 := by
    funext e
    by_cases he : e ∈ K
    · exact retained_mem R K _ e he
    · exact (retained_out R K _ e he).trans (ht e he)
  rw [D.overwriteB_apply, hc, h, map_zero, neg_zero, sub_zero]

end SHIGURE.Ariadne.Network.Primitives
