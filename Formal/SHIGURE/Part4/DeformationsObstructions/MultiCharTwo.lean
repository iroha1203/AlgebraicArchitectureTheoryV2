import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRead
import Formal.SHIGURE.Part4.HomologicalFoundations.JetClass

/-! # Two parameters and a single jet in characteristic two, Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace CharTwo
open MvPolynomial
variable {k : Type u} [CommRing k] [CharP k 2]

/-- In characteristic two, the assignment with two independent
parameters already satisfies the law x² = 0 without any correction. -/
theorem pair (a b : k) : pack₂ 0 a b 0 ^ 2 = 0 := by
  change _ = pack₂ 0 0 0 0
  have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  simp only [pow_two,pack₂_mul,zero_mul,mul_zero,zero_add,add_zero]
  rw [mul_comm b a,← two_mul,h,zero_mul]

/-- The bilinear coefficient of the one-variable square really vanishes
as a form, before passing to a Jacobian cokernel. -/
theorem vanishing (a b : Unit → k) :
    (terms (0 : Unit → k) (X () ^ 2)).b a b = 0 := by
  have h := read_pair (0 : Unit → k) (X () ^ 2) a b
  rw [map_pow,aeval_X] at h
  have e := (pair (a ()) (b ())).symm.trans h
  exact (pack₂_eq.mp (show pack₂ 0 0 0 (0 : k) = _ from e)).2.2.2.symm

/-- In contrast, even an arbitrary correction over a single parameter
cannot solve the law through order two. -/
theorem contrast (k : Type u) [CommRing k] [CharP k 2] [Nontrivial k] :
    (∀ a b : Unit → k, (terms (0 : Unit → k) (X () ^ 2)).b a b = 0) ∧
    ¬ ∃ y : Jet.RingAt k 3, Jet.reduce k y = Jet.eps k 2 ∧ y ^ 2 = 0 := by
  refine ⟨vanishing,?_⟩
  rintro ⟨y,h,hy⟩
  exact Jet.eps_square_ne k ((Jet.lift_square k h).symm.trans hy)

end CharTwo

end SHIGURE.Mixed
