import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber

/-!
# Inverse coordinates of marked lifts (Setting 12.1 and Theorem 12.2)

The unit equation already holds in the coordinate ring. Its image determines
the inverse entry of the recovered diagram over every coefficient algebra.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open SemanticChanges.CompletionCandidates ConstrainedChanges MvPolynomial

universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R)

/-- The inverse relation of Setting 12.1 is a generator of the chart ideal. -/
theorem quotient_inverse_mul (Q : PolynomialEvaluationChart k) (j : Fin Q.unitCount) :
    Ideal.Quotient.mk Q.equationIdeal (X (Sum.inr j)) *
      Ideal.Quotient.mk Q.equationIdeal (rename Sum.inl (Q.unitValue j)) = 1 := by
  have h : Ideal.Quotient.mk Q.equationIdeal (Q.inverseEquation j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  simpa only [PolynomialEvaluationChart.inverseEquation, map_sub, map_mul, map_one,
    sub_eq_zero] using h

/-- At any chart point, including every marked lift, the value of the adjoined
variable is the unique inverse of the polynomial on the original coordinates. -/
theorem inverse_mul_iff (Q : PolynomialEvaluationChart k) (f : Q.CoordinateRing →ₐ[k] B)
    (j : Fin Q.unitCount) (z : B) :
    z * aeval (Q.pointEquiv f).val (Q.unitValue j) = 1 ↔
      z = f (Ideal.Quotient.mk Q.equationIdeal (X (Sum.inr j))) := by
  let g := f.comp (Ideal.Quotient.mkₐ k Q.equationIdeal)
  have heval : g.comp (rename Sum.inl) = aeval (Q.pointEquiv f).val := by
    ext i
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    rfl
  have h : f (Ideal.Quotient.mk Q.equationIdeal (X (Sum.inr j))) *
      aeval (Q.pointEquiv f).val (Q.unitValue j) = 1 := by
    rw [← heval]
    exact (map_mul f _ _).symm.trans
      ((congrArg f (quotient_inverse_mul Q j)).trans (map_one f))
  exact ⟨fun hz => left_inv_eq_right_inv hz ((mul_comm _ _).trans h), fun hz => hz.symm ▸ h⟩

/-- Theorem 12.2 recovers the original named inverse from the corresponding
quotient variable of the lifted point, with its chart enumeration undone. -/
theorem lifts_unitInverse (g : Points P D π) (i : P.UnitName) :
    (lifts P D π g).val.toCandidate.unitInverse i =
      g.val (Ideal.Quotient.mk P.chart.equationIdeal (X (Sum.inr (P.unitEnumeration i)))) := by
  change (P.ringPointCandidateEquiv g.val).toSemantic.toCandidate.unitInverse i = _
  rw [CandidateDiagram.toSemantic_toCandidate]
  apply (inverse_mul_iff P.chart g.val (P.unitEnumeration i) _).mp
  change (P.ringPointCandidateEquiv g.val).unitInverse i *
    aeval (P.chart.pointEquiv g.val).val (rename P.coordinateEnumeration
      (P.unitValue (P.unitEnumeration.symm (P.unitEnumeration i)))) = 1
  rw [Equiv.symm_apply_apply]
  erw [P.chart_eval_rename (P.chart.pointEquiv g.val).val (P.unitValue i)]
  exact (P.ringPointCandidateEquiv g.val).unitEquation i

/-- The specified reduction of a semantic lift preserves every original inverse. -/
theorem reduce_unitInverse (E : Solutions P D π) (i : P.UnitName) :
    π (E.val.toCandidate.unitInverse i) = D.toCandidate.unitInverse i := by
  rw [← semanticDiagramCoefficientFunctor_unitInverse π E.val i, E.property]

/-- Reducing a lifted quotient variable gives the named inverse of the fixed diagram. -/
theorem reduce_inverse_variable (g : Points P D π) (i : P.UnitName) :
    π (g.val (Ideal.Quotient.mk P.chart.equationIdeal (X (Sum.inr (P.unitEnumeration i))))) =
      D.toCandidate.unitInverse i := by
  rw [← lifts_unitInverse P D π g i, reduce_unitInverse]

end SHIGURE.MarkedLift
