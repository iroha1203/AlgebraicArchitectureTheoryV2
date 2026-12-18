import Formal.SHIGURE.Part4.DeformationsObstructions.MultiMultiply
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSum
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSymmetry

/-! # Existence of the three coefficient functions of Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)

/-- Expand monomials one coordinate at a time, preserving symmetry
and separate linearity without inverting an integer. -/
theorem exists_terms : ∃ F : Terms ι k, F.Symmetric ∧ F.Expands a p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨Terms.empty ι k,Terms.empty_symmetric,Terms.empty_expands a r⟩
  | add p q hp hq =>
    obtain ⟨F,h,g⟩ := hp
    obtain ⟨G,u,v⟩ := hq
    exact ⟨_,h.plus u,g.plus v⟩
  | mul_X p i hp =>
    obtain ⟨F,h,g⟩ := hp
    exact ⟨_,h.nextTerm a p i,g.nextTerm i⟩

/-- The three coefficients of Setting 12.15, recovered below from the
uncorrected substitutions. -/
def terms : Terms ι k := (exists_terms a p).choose

/-- These coefficients are symmetric and linear in the first argument. -/
theorem symmetric : (terms a p).Symmetric := (exists_terms a p).choose_spec.1

/-- The coefficients evaluate both parameter substitutions, including corrections. -/
theorem expands : (terms a p).Expands a p := (exists_terms a p).choose_spec.2

end SHIGURE.Mixed
