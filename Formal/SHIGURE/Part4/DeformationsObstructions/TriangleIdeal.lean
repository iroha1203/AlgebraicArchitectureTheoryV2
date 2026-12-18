import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRing
import Mathlib.RingTheory.Ideal.Span

/-!
# The two-element ideal in Example 12.14

## Implementation notes

The basis in (12.8) sends 1 to `eta`. An explicit inverse reads the ε-coordinate,
so the equivalence records the chosen generator as well as the size of the ideal.
An equivalence obtained from cardinality alone would require a separate argument
for compatibility with addition.
-/

namespace SHIGURE.Triangle

open scoped DualNumber

/-- In Example 12.14 only the constant term of the dual number contributes to a
multiple of `eta`. -/
theorem mul_eta (x : Ring) : x * eta = (0, TrivSqZeroExt.inr x.2.fst) := by
  refine Prod.ext (mul_zero x.1) ?_
  change x.2 * ε = TrivSqZeroExt.inr x.2.fst
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, TrivSqZeroExt.fst_inr]
  · rw [DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps, mul_one, mul_zero,
      add_zero, TrivSqZeroExt.snd_inr]

/-- The principal ideal of the second residual in Example 12.14 has exactly
the two elements distinguished by `eta_ne_zero`. -/
theorem mem_span_eta_iff (x : Ring) :
    x ∈ Ideal.span ({eta} : Set Ring) ↔ x = 0 ∨ x = eta := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_eta]
    have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases₂ y.2.fst with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Ideal.zero_mem _
    · exact Ideal.mem_span_singleton_self eta

/-- The additive identification of the coefficient group in Example 12.14,
with inverse given by the ε-coordinate. -/
def etaIdealEquiv : ZMod 2 ≃+ Ideal.span ({eta} : Set Ring) where
  toFun a := ⟨(0, TrivSqZeroExt.inr a), Ideal.mem_span_singleton'.mpr
    ⟨(0, TrivSqZeroExt.inl a), mul_eta _⟩⟩
  invFun x := x.val.2.snd
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    change ((0, TrivSqZeroExt.inr x.val.2.snd) : Ring) = x.val
    rcases (mem_span_eta_iff x.val).mp x.property with h | h <;> rw [h] <;> rfl
  map_add' a b := Subtype.ext <|
    Prod.ext (zero_add (0 : ZMod 2)).symm (TrivSqZeroExt.inr_add (ZMod 2) a b)

/-- The basis used in (12.8) is the image of the field unit under `etaIdealEquiv`. -/
theorem etaIdealEquiv_one : (etaIdealEquiv 1).val = eta := rfl

/-- Adding the generator twice in the ambient ring of Example 12.14 gives zero. -/
theorem eta_add_eta : eta + eta = 0 := by
  have h := congrArg Subtype.val (map_add etaIdealEquiv 1 1)
  rw [show (1 : ZMod 2) + 1 = 0 by decide, map_zero] at h
  exact h.symm

/-- The nonzero generator in Example 12.14 has exact additive order two. -/
theorem addOrderOf_eta : addOrderOf eta = 2 := by
  exact addOrderOf_eq_prime (by rw [two_nsmul, eta_add_eta]) eta_ne_zero

end SHIGURE.Triangle
