import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLine

/-! # The square-zero quotient maps of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]

namespace TopLine
variable (L : TopLine k B)

open scoped Ideal.Quotient

/-- The common description of the first-order pair ring and Q₂. -/
abbrev Lower := B ⧸ L.ideal

/-- Kill the highest term and retain all the remaining coefficients. -/
def project : B →ₐ[k] L.Lower := Ideal.Quotient.mkₐ k L.ideal

/-- The quotient map is a surjection as required by Theorem 12.2. -/
theorem onto : Function.Surjective L.project := Ideal.Quotient.mk_surjective

/-- Its kernel is exactly the span of the indicated monomial. -/
theorem kernel : RingHom.ker L.project = L.ideal := Ideal.mk_ker

/-- The specified quotient extension is square-zero. -/
theorem square_zero : RingHom.ker L.project ^ 2 = ⊥ := by rw [L.kernel,L.square]

/-- Two representatives differ only in the top term. -/
theorem project_eq (x y : B) :
    L.project x = L.project y ↔ ∃ t, L.line t + y = x := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,L.kernel,L.mem]
  exact exists_congr fun _ => eq_sub_iff_add_eq

/-- The constant term factors through this quotient. -/
def base : L.Lower →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ L.constant (by
    intro x hx
    obtain ⟨t,rfl⟩ := (L.mem x).mp hx
    exact L.zero t)

/-- The origin on the quotient recovers the same scalar. -/
theorem base_project (x : B) : L.base (L.project x) = L.constant x := rfl

end TopLine

end SHIGURE.Mixed
