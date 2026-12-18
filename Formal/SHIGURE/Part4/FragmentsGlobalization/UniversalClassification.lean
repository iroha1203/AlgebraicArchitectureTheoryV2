import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRead

/-! # Classifying the lifts by the actual integer changes -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

/-- Values of a realized solution on the actual quotient coordinates. -/
theorem realize_c (x : Protocol.Points a) (n : ℕ) :
    (realize a x).val (c n) = infinitesimal a (x.val n) := by
  let e := Protocol.algebraPoints y (Thick a)
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply (liftPoint a x))) n

/-- Classification of all lifts of this reduced point. -/
def classification : Lifts a ≃ Protocol.Points a where
  toFun := read a
  invFun := realize a
  left_inv p := by
    apply Subtype.ext
    apply (Protocol.algebraPoints y (Thick a)).injective
    apply Subtype.ext
    funext n
    exact (realize_c a (read a p) n).trans (entry a p n)
  right_inv x := by
    apply Subtype.ext
    funext n
    exact congrArg (component a) (realize_c a x n)

open CategoryTheory SemanticChanges.AffineProtocol

/-- The equivalence retains the actual operations of the integer problem. -/
def changes : Lifts a ≃ (fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ a) :=
  (classification a).trans (Protocol.arrows a).symm

/-- Applying the lifted arrow to any state adds precisely the infinitesimal
multiple of the integer offset. -/
theorem action (p : Lifts a) (n : ℕ) (x : Thick a) :
    stateValue (represented (Thick a) p.val) n x =
      x + infinitesimal a ((classification a p).val n) := by
  rw [operation]
  exact congrArg (x + ·) (entry a p n).symm

end SHIGURE.Universal
