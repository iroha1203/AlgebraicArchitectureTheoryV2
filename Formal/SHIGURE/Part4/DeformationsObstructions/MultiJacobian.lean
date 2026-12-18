import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRead
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRow

/-! # The directional coefficient in Setting 12.15 is the usual Jacobian -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)

open FirstOrder

/-- The first component of the simultaneous expansion agrees with
the matrix calculation of Theorem 12.4 when the coordinates are finite. -/
theorem directional [Fintype ι] (v : ι → k) :
    (terms a p).d v = row a p ⬝ᵥ v := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← terms_unique a _ Terms.empty_symmetric (Terms.empty_expands a r),row_C,
      zero_dotProduct]
    rfl
  | add p q hp hq =>
    rw [← terms_unique a _ ((symmetric a p).plus (symmetric a q))
      ((expands a p).plus (expands a q)),row_add,add_dotProduct,← hp,← hq]
    rfl
  | mul_X p i hp =>
    rw [← terms_unique a _ ((symmetric a p).nextTerm a p i) ((expands a p).nextTerm i),
      row_mul,row_X,aeval_X,add_dotProduct,smul_dotProduct,smul_dotProduct,
      single_one_dotProduct,smul_eq_mul,smul_eq_mul,← hp]
    simp only [Terms.nextTerm]
    rw [add_comm,mul_comm ((terms a p).d v)]

end SHIGURE.Mixed
