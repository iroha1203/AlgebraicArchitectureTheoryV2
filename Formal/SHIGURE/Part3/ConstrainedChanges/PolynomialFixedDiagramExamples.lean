import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGeneratedEvaluation

/-!
# Fixed reference squares over the integers

A common rank-one carrier, fixed frame with its inverse, and typed Law give
both records before imposing the fixed reference square. The only varying
entry is the matrix of the edge compared with the reference identity.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.FixedDiagramExamples

open MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges
open scoped BigOperators

private abbrev shape : DiagramSignature where
  carrierCount := 1
  rank _ := 1
  primitiveCount := 1
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 0
  fixedSort _ := False
  fixedPrimitive _ := False
  fixedPrimitive_input _ h := h.elim
  fixedPrimitive_output _ h := h.elim
  edgeCount := 1
  source _ := 0
  target _ := 0
  fixedCount := 1
  fixedCarrier _ := 0
  parameterCount := 0

private def scalarMatrix (n : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => n

private def datum (n : ℤ) : SyntaxData shape ℤ where
  primitive _ _ := 0
  edge _ := scalarMatrix n
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private abbrev coefficients := RingHom.id ℤ

private def referenceArrow : FixedArrow shape ℤ where
  edge := 0
  source := ⟨0, rfl⟩
  target := ⟨0, rfl⟩
  reference := 1

private abbrev lawSort := shape.originalSort 0

/-- Adding zero is a written Law on the original rank-one carrier. -/
private def law : TypedDiagramEquation shape ℤ where
  variableCount := 1
  lawContext _ := lawSort
  output := lawSort
  left := .add (.variable (0 : Fin 1)) (.zero _)
  right := .variable (0 : Fin 1)

private abbrev display : Display shape ℤ where
  kind _ := false
  lawCount := 1
  law _ := law
  translationCount := 0
  translation := Fin.elim0
  pathCount := 0
  path := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev fixedValues : PolynomialDiagramSchema.FixedValues shape ℤ :=
  fun f _ => f.property.elim

private abbrev baseline := display.schema.generatedPresentation fixedValues

private theorem run_identity {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x = x := by
  change ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (algebraMap ℤ T)).mulVec x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private theorem law_holds (n : ℤ) : EquationHolds coefficients (datum n).evaluate law := by
  intro T _ _ x
  funext j
  change x (show Fin 1 from 0) j + 0 = x (show Fin 1 from 0) j
  exact add_zero _

private theorem base_admissible (n : ℤ) :
    SemanticAdmissible baseline coefficients (datum n).evaluate := by
  refine ⟨?_, ?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
  · rw [coefficients_evaluate]
    intro f j ν _
    change MvPolynomial.coeff ν (0 : MvPolynomial (shape.InputCoordinate f) ℤ) = 0
    simp
  · apply (display.schema.generated_equations_iff fixedValues coefficients _).mpr
    exact ⟨(display.laws_iff coefficients _).mpr
      ⟨fun _ => law_holds n, fun i => i.elim0, fun i => i.elim0⟩, fun f _ => f.property.elim⟩
  · intro T _ _ a x
    have frame : (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run
        ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x) = x :=
      (run_identity _).trans (run_identity x)
    exact ⟨frame, frame⟩

private theorem square_iff (n : ℤ) : referenceArrow.Holds coefficients (datum n) ↔ n = 1 := by
  change (1 : Matrix (Fin 1) (Fin 1) ℤ) * scalarMatrix n =
    (1 : Matrix (Fin 1) (Fin 1) ℤ).map coefficients * 1 ↔ n = 1
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · intro h
    simpa only [scalarMatrix, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ => M 0 0) h
  · rintro rfl
    funext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp only [scalarMatrix, Matrix.one_apply_eq]

/-- The edge matrix equal to the reference identity passes its square and all generated residuals. -/
theorem identity_fixed_square :
    referenceArrow.Holds coefficients (datum 1) ∧
      ∀ i j, MvPolynomial.eval₂ coefficients (datum 1).slot (referenceArrow.residual i j) = 0 := by
  have h : referenceArrow.Holds coefficients (datum 1) := (square_iff 1).mpr rfl
  exact ⟨h, (referenceArrow.residual_iff coefficients _).mpr h⟩

/-- Replacing the sole edge entry by two fails the same square and its unique written residual. -/
theorem doubled_fixed_square_fails :
    ¬ referenceArrow.Holds coefficients (datum 2) ∧
      MvPolynomial.eval₂ coefficients (datum 2).slot
        (referenceArrow.residual (0 : Fin 1) (0 : Fin 1)) ≠ 0 := by
  have bad : ¬ referenceArrow.Holds coefficients (datum 2) :=
    fun h => (by decide : (2 : ℤ) ≠ 1) ((square_iff 2).mp h)
  refine ⟨bad, fun h => bad ((referenceArrow.residual_iff coefficients _).mp ?_)⟩
  intro i j
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  simpa only [hi, hj] using h

private theorem scalar_run_at_one (n : ℤ) :
    (NaturalLinearMap.ofMatrix (scalarMatrix n)).run (S := ℤ) (fun _ => 1) 0 = n := by
  change ((scalarMatrix n).map (algebraMap ℤ ℤ)).mulVec (fun _ => 1) 0 = n
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, scalarMatrix,
    Algebra.algebraMap_self_apply, mul_one]

/-- The identity edge satisfies the typed Law and both inverse equations, and its natural square
commutes over every test algebra. -/
theorem identity_natural_fixed_square :
    SemanticAdmissible baseline coefficients (datum 1).evaluate ∧
      referenceArrow.NaturalSquare coefficients (datum 1).evaluate := by
  refine ⟨base_admissible 1, (referenceArrow.naturalSquare_iff coefficients _).mpr ?_⟩
  simpa only [coefficients_evaluate] using identity_fixed_square.1

/-- The second record satisfies the same baseline conditions. Its natural square fails on the
unit vector over the test algebra of integers, with outputs two and one. -/
theorem doubled_natural_fixed_square_fails :
    SemanticAdmissible baseline coefficients (datum 2).evaluate ∧
      ¬ referenceArrow.NaturalSquare coefficients (datum 2).evaluate := by
  refine ⟨base_admissible 2, ?_⟩
  intro h
  have htest := h ℤ (fun _ => 1)
  change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run
      ((NaturalLinearMap.ofMatrix (scalarMatrix 2)).run (fun _ => (1 : ℤ))) =
    (NaturalLinearMap.ofMatrix ((1 : Matrix (Fin 1) (Fin 1) ℤ).map coefficients)).run
      ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run (fun _ => (1 : ℤ))) at htest
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at htest
  simp only [run_identity] at htest
  exact (by decide : (2 : ℤ) ≠ 1) ((scalar_run_at_one 2).symm.trans (congrFun htest 0))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.FixedDiagramExamples
