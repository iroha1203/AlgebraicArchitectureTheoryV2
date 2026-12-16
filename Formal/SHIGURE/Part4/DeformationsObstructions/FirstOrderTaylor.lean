import Mathlib.Tactic.LinearCombination
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRow
import Formal.SHIGURE.Part4.HomologicalFoundations.JetTangent

/-!
# Expansion in the actual dual numbers of Example 12.3

Use the quotient by the square of the indeterminate also used for the
second-order lifting example. The proof only uses multiplication and the
square-zero identity, with no denominators or restrictions on characteristic.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial Jet
variable {k ι : Type*} [CommRing k]

/-- The dual number with given constant and linear coefficients. -/
def jet (a b : k) : RingAt k 2 :=
  algebraMap k (RingAt k 2) a + algebraMap k (RingAt k 2) b * eps k 2

/-- Forgetting the infinitesimal part recovers the base point. -/
theorem constant (a b : k) : origin k 2 (by decide) (jet a b) = a := by
  rw [jet, map_add, map_mul, origin_eps, mul_zero, add_zero, AlgHom.commutes]
  rfl

/-- The coefficient of the infinitesimal part is unique, including over the zero ring. -/
theorem jet_injective (a : k) : Function.Injective (jet a) := by
  intro b c h
  apply top_injective k 1
  simpa only [pow_one] using add_left_cancel (show algebraMap k (RingAt k 2) a + _ = _ from h)

/-- Every point over the chosen constant has the indicated form. -/
theorem exists_jet {a : k} {z : RingAt k 2} (h : origin k 2 (by decide) z = a) :
    ∃ b, z = jet a b := by
  have e : origin k 2 (by decide) (z - algebraMap k (RingAt k 2) a) = 0 := by
    rw [map_sub, h, AlgHom.commutes]
    exact sub_self _
  obtain ⟨b, hb⟩ := (origin_zero_iff k _).mp e
  rw [Algebra.smul_def, sub_eq_iff_eq_add'] at hb
  exact ⟨b, hb⟩

/-- The equation in dual numbers separates into two scalar equations. -/
theorem jet_zero (a b : k) : jet a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by rw [← constant a b, h, map_zero]
    exact ⟨ha, jet_injective a (h.trans (by simp [jet, ha]))⟩
  · rintro ⟨rfl, rfl⟩
    simp [jet]

/-- Multiplication of first-order coordinates gives the product rule. -/
theorem jet_mul (a b c d : k) : jet a b * jet c d = jet (a * c) (c * b + a * d) := by
  unfold jet
  rw [map_add, map_mul, map_mul, map_mul]
  linear_combination algebraMap k (RingAt k 2) b * algebraMap k (RingAt k 2) d * eps_pow k 2

variable [Fintype ι] (x v : ι → k)

/-- The Taylor expansion of Theorem 12.4 for every ambient polynomial. -/
theorem taylor (p : MvPolynomial ι k) :
    aeval (fun i => jet (x i) (v i)) p = jet (aeval x p) (row x p ⬝ᵥ v) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [row_C, jet]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, row_add, add_dotProduct]
    simp only [jet, map_add, add_mul]
    ac_rfl
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, jet_mul, map_mul, aeval_X, row_mul, row_X,
      aeval_X, add_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct,
      smul_eq_mul, smul_eq_mul]

end SHIGURE.FirstOrder
