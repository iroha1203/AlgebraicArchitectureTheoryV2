import Formal.SHIGURE.Part4.DeformationsObstructions.AxesPoint

/-!
# Transverse intersection of the coordinate axes (Example 12.10)

Implementation notes. In the iterated polynomial ring k[x][y], the inner
variable x is a constant polynomial in y. This presentation makes evaluation
at y = 0 available directly, avoiding a change of variables from MvPolynomial.
The singleton list for (x) feeds the Koszul resolution of Lemma C.3.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Axes
open Polynomial CategoryTheory DerivedTensor RingTheory.Sequence

universe u
variable (k : Type u) [Field k]

/-- The first ideal (x) of the plane in Example 12.10. -/
abbrev horizontal : Ideal k[X][X] := Ideal.ofList [(C X : k[X][X])]

/-- The second ideal (y) of the plane in Example 12.10. -/
abbrev vertical : Ideal k[X][X] := Ideal.span {(X : k[X][X])}

/-- Identify the Koszul presentation of (x) with its principal ideal. -/
theorem horizontal_eq : horizontal k = Ideal.span {(C X : k[X][X])} := by
  simp [horizontal, Ideal.ofList]

/-- Evaluation at y = 0 identifies the second quotient with k[x]. -/
def evalAtYZero : (k[X][X] ⧸ vertical k) ≃ₐ[k[X]] k[X] :=
  (Ideal.quotientEquivAlgOfEq k[X] (I := vertical k)
    (J := Ideal.span {(X : k[X][X]) - C 0}) (by simp [vertical])).trans
      (quotientSpanXSubCAlgEquiv 0)

/-- Compute the image of a representative under evaluation on the second axis. -/
theorem evalAtYZero_mk (p : k[X][X]) :
    evalAtYZero k (Ideal.Quotient.mk (vertical k) p) = p.eval 0 := by
  simp [evalAtYZero]

/-- The ambient regularity hypothesis of Theorem 12.9 holds since k[x][y] is a domain. -/
theorem plane_regular : IsWeaklyRegular k[X][X] [(C X : k[X][X])] := by
  rw [isWeaklyRegular_singleton_iff]
  exact fun _ _ h => mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) h

/-- In Example 12.10 multiplication by x stays injective modulo (y). -/
theorem quotient_regular :
    IsWeaklyRegular (k[X][X] ⧸ vertical k) [(C X : k[X][X])] := by
  rw [isWeaklyRegular_singleton_iff]
  intro a b h
  change Ideal.Quotient.mk (vertical k) (C X) * a =
    Ideal.Quotient.mk (vertical k) (C X) * b at h
  apply (evalAtYZero k).injective
  apply mul_left_cancel₀ (X_ne_zero (R := k))
  simpa only [map_mul, evalAtYZero_mk, eval_C] using congrArg (evalAtYZero k) h

/-- Example 12.10 over any field, vanishing in every positive degree by Lemma C.3. -/
theorem plane_tor_vanish (n : ℕ) :
    Limits.IsZero (tor (factor (horizontal k)) (factor (vertical k)) (n+1)) :=
  Koszul.tor_vanish (factor (vertical k)) [(C X : k[X][X])]
    (plane_regular k) (quotient_regular k) n

/-- The comparison of Theorem 12.9 is a quasi-isomorphism for the two axes. -/
theorem plane_comparison : QuasiIso (comparison (horizontal k) (vertical k)) :=
  comparison_of_regular (horizontal k) (vertical k) [(C X : k[X][X])] rfl
    (plane_regular k) (quotient_regular k)

end SHIGURE.LawIntersection.Axes
