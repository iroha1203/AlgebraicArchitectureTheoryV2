import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePolynomial

/-! # The principal conormal line in Proposition 12.23

## Implementation notes

Use the quotient action on the conormal module. Cancellation only
takes place in the ambient domain, so no domain hypothesis on the
coordinate algebra of the two axes is required.
-/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open Algebra Extension
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
  (P : Extension.{u} B A) (x : P.ker) (gen : P.ker = Ideal.span {x.val})

include gen in
/-- Multiples of the relation class account for every conormal vector. -/
theorem multiples : Function.Surjective (fun a : A => a • Extension.Cotangent.mk x) := by
  intro y
  obtain ⟨z,rfl⟩ := Extension.Cotangent.mk_surjective y
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (gen ▸ z.property : z.val ∈ Ideal.span {x.val})
  refine ⟨algebraMap P.Ring A c, ?_⟩
  dsimp only
  rw [algebraMap_smul, ← map_smul]
  exact congrArg Extension.Cotangent.mk (Subtype.ext ((mul_comm _ _).trans hc.symm))

include gen in
/-- Cancelling the nonzero relation identifies all dependencies on its class. -/
theorem independent [IsDomain P.Ring] (hx : x.val ≠ 0) (a : A)
    (h : a • Extension.Cotangent.mk x = 0) : a = 0 := by
  obtain ⟨b,rfl⟩ := P.algebraMap_surjective a
  rw [algebraMap_smul, ← map_smul, Extension.Cotangent.mk_eq_zero_iff] at h
  change b * x.val ∈ P.ker ^ 2 at h
  simp only [gen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  change b ∈ P.ker
  simp only [gen,Ideal.mem_span_singleton]
  refine ⟨c,mul_left_cancel₀ hx ?_⟩
  rw [mul_comm x.val b,hc,pow_two,mul_assoc]

/-- The generator exhibits the conormal module as a free line. -/
def principal [IsDomain P.Ring] (hx : x.val ≠ 0) (hg : P.ker = Ideal.span {x.val}) :
    A ≃ₗ[A] P.Cotangent :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton A _ (Extension.Cotangent.mk x))
    ⟨(injective_iff_map_eq_zero _).mpr (independent P x hg hx), multiples P x hg⟩

end SHIGURE.AxisLaw
