import Formal.SHIGURE.Part4.DeformationsObstructions.RequestBase

/-! # Reinterpretation over the demand algebra in Proposition 12.20

## Implementation notes

The external variables become coefficients in a relative polynomial
ring. This keeps the chosen variation fixed in the lift problem, while
a presentation over k alone would also permit the external parameters
to change.
-/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- Move the prescribed variables into the coefficient ring. -/
def relative (i : J) : MvPolynomial Z (MvPolynomial T k) := sumToIter k Z T (F i)

/-- Substitution order does not change the evaluation, for any
target ring and any chosen demand. -/
theorem substitute {R : Type u} [CommRing R] [Algebra k R]
    (d : T → R) (v : Z → R) (p : MvPolynomial (Z ⊕ T) k) :
    letI := (aeval (R := k) d).toAlgebra
    aeval (R := MvPolynomial T k) v (sumToIter k Z T p) = aeval (Sum.elim v d) p := by
  letI := (aeval (R := k) d).toAlgebra
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [sumToIter_C, aeval_C, aeval_C]
    exact aeval_C d r
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X]
    cases i with
    | inl j => rw [sumToIter_Xl,aeval_X]; rfl
    | inr i =>
      rw [sumToIter_Xr,aeval_C]
      exact congrArg (_ * ·) (aeval_X d i)

/-- Original evaluation over the dual numbers, with the base map fixed. -/
theorem relative_eval (u : Z → k) (i : J) :
    letI := (demand t τ).toAlgebra
    aeval (fun j => jet (z j) (u j)) (relative F i) = aeval (values t z τ u) (F i) :=
  substitute (fun i => jet (t i) (τ i)) (fun j => jet (z j) (u j)) (F i)

/-- The internal presentation specializes to the original scalar point. -/
theorem relative_zero (h : Solves F t z) (i : J) :
    letI := (aeval (R := k) t).toAlgebra
    aeval z (relative F i) = 0 := (substitute t z (F i)).trans (h i)

end SHIGURE.Request
