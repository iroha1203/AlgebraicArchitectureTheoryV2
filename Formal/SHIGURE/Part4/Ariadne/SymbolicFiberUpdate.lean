import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInsert

/-! # Updating the right hand side in Theorem 11.11

## Implementation notes

The three formulas `rhs_difference`, `section_update` and `reconstruction_update`
compare expressions at arbitrary ambient values.
Here a linear extension of the section supplies such an expression even outside
the public relation. On actual points of (11.9), the increment belongs to the
image of D, so `recov_update` uses the original section directly.
-/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p q : P)

/-- The affine constant of Theorem 11.11 cancels in the update of `atValue`. -/
theorem rhs_difference :
    (atValue S M q).r - (atValue S M p).r = M (q - p) := by
  change S.r + M q - (S.r + M p) = M (q - p)
  rw [add_sub_add_left_eq_sub, map_sub]

/-- Theorem 11.11. The public equation in `relation` uses the same quotient
at both values, including when either relation is empty. -/
theorem public_rhs_difference :
    (LinearMap.range S.D).mkQ (atValue S M q).r -
        (LinearMap.range S.D).mkQ (atValue S M p).r =
      (LinearMap.range S.D).mkQ (M (q - p)) := by
  rw [← map_sub, rhs_difference]

/-- At a fixed public value the residual in (11.9) has the same increment
as the full equation, before testing membership in the image. -/
theorem residual_difference (z : Z) :
    ((atValue S M q).r - S.F z) - ((atValue S M p).r - S.F z) = M (q - p) := by
  rw [sub_sub_sub_cancel_right, rhs_difference]

/-- The affine term of Theorem 11.11 can be compared for any ambient
linear map, in particular any extension of the chosen lift. -/
theorem section_update (σ : V →ₗ[k] X) (z : Z) :
    σ ((atValue S M q).r - S.F z) - σ ((atValue S M p).r - S.F z) =
      σ (M (q - p)) := by
  rw [← map_sub, residual_difference]

/-- The expression in (11.9) retains the entire internal coordinate
under any update, without requiring a solution at either value. -/
theorem reconstruction_update (σ : V →ₗ[k] X) (z : Z) (h : internal S) :
    (σ ((atValue S M q).r - S.F z) + h.val) -
        (σ ((atValue S M p).r - S.F z) + h.val) =
      σ (M (q - p)) := by
  rw [add_sub_add_right_eq_sub, section_update]

/-- Theorem 11.11. A single ambient formula extends the section of (11.9)
and recovers the private component at every point of every fiber. -/
theorem exists_reconstruction_formula :
    ∃ σ : V →ₗ[k] X, σ.comp (LinearMap.range S.D).subtype = s.lift ∧
      ∀ (v : P) (a : Point (atValue S M v)),
        (recov (atValue S M v) s a).val.1 =
          σ ((atValue S M v).r - S.F a.1.val) + a.2.val := by
  obtain ⟨σ, hσ⟩ := s.lift.exists_extend
  refine ⟨σ, hσ, fun v a => ?_⟩
  exact congrArg (fun x => x + a.2.val)
    (LinearMap.congr_fun hσ.symm (residual (atValue S M v) a.1))

/-- For two points with a common public value, the difference of residuals
witnesses that the update lies in the domain of the section of (11.9). -/
theorem update_mem_range (a : relation (atValue S M p)) (b : relation (atValue S M q))
    (hz : a.val = b.val) : M (q - p) ∈ LinearMap.range S.D := by
  rw [← residual_difference S M p q b.val]
  have ha : (atValue S M p).r - S.F a.val ∈ LinearMap.range S.D :=
    (residual (atValue S M p) a).property
  rw [hz] at ha
  exact (LinearMap.range S.D).sub_mem (residual (atValue S M q) b).property ha

/-- Theorem 11.11. Holding both coordinates fixed, actual recovery changes
by the original section applied to the parameter increment. -/
theorem recov_update (a : Point (atValue S M p)) (b : Point (atValue S M q))
    (hz : a.1.val = b.1.val) (hh : a.2.val = b.2.val) :
    (recov (atValue S M q) s b).val.1 - (recov (atValue S M p) s a).val.1 =
      s.lift ⟨M (q - p), update_mem_range S M p q a.1 b.1 hz⟩ := by
  obtain ⟨σ, hσ, hrec⟩ := exists_reconstruction_formula S M s
  rw [hrec q b, hrec p a, hz, hh, reconstruction_update S M p q σ b.1.val b.2]
  exact LinearMap.congr_fun hσ ⟨M (q - p), update_mem_range S M p q a.1 b.1 hz⟩

end SHIGURE.Ariadne.Symbolic
