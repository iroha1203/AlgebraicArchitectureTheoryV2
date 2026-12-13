import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticResidual

/-! # One moving sort with the Law f(x) = 2x

There is no distinguished arithmetic symbol in this signature. The same
independent family of linear operations is tested at two different parameters.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticExample

open RealizationFamilies

/-- A single unary operation on a variable sort, with no extra symbols. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Quantity := Empty
  Rel := Empty
  Partial := Empty
  totalArity _ := ⟨[()], ()⟩
  quantityArity q := nomatch q
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- The example of Proposition 7.9 has no relation symbols. -/
instance : IsEmpty signature.Rel := ⟨fun r => nomatch r⟩

/-- Only total primitives are used in this example of Proposition 7.9. -/
instance : IsEmpty signature.Partial := ⟨fun p => nomatch p⟩

/-- Choose the operation by its action on every algebra. -/
def scaling (a : ℤ) : NaturalStructure ℤ signature (fun _ => 1) where
  total _ :=
    { app := fun S _ _ x _ => algebraMap ℤ S a * x ⟨⟨(), .here⟩, 0⟩
      naturality := fun f x _ => by rw [map_mul, f.commutes]; rfl }
  quantity q := nomatch q

/-- A genuine Chapter 6 scalar term on the right, with the original input on the left. -/
def twice : PolynomialLaw ℤ signature [()] () where
  left := .total () (fun _ => .var .here)
  right := .smul 2 (.var .here)

/-- Doubling succeeds simultaneously on all coefficient algebras. -/
theorem doubling : (scaling 2).satisfiesLaw (RingHom.id ℤ) twice := by
  intro S _ _ x
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

/-- Definition 6.1 Law test. Evaluating the identity scaling at one in the ground algebra refutes
the equation requiring doubling on all algebras. -/
theorem identity_fails : ¬ (scaling 1).satisfiesLaw (RingHom.id ℤ) twice := by
  intro h
  have e := congrFun (h ℤ ⟨fun _ _ => 1⟩) 0
  change algebraMap ℤ ℤ 1 * 1 = algebraMap ℤ ℤ 2 * 1 at e
  simp at e

/-- The same distinction is visible to the monomial test. -/
theorem coefficient_test :
    (∀ j m, MvPolynomial.coeff m ((scaling 2).arithmeticResidual (RingHom.id ℤ) twice j) = 0) ∧
    ¬ (∀ j m, MvPolynomial.coeff m ((scaling 1).arithmeticResidual (RingHom.id ℤ) twice j) = 0) :=
  ⟨((scaling 2).satisfiesLaw_iff_coeff_zero _ _).mp doubling,
   fun h => identity_fails (((scaling 1).satisfiesLaw_iff_coeff_zero _ _).mpr h)⟩

end SHIGURE.PolynomialRealizations.ArithmeticExample
