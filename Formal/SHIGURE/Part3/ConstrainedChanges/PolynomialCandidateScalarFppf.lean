import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartReflection

/-! # Effective reflection of scalar vanishing and invertibility -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open AlgebraicGeometry CategoryTheory SchemeDescent MvPolynomial

variable {k : Type u} [CommRing k]
    (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)

/-- Encode vanishing by one coordinate equation to reflect the Theorem 8.6 zero test along an fppf
cover. -/
private def scalarZeroChart : PolynomialEvaluationChart k where
  coordinateCount := 1
  equationCount := 1
  unitCount := 0
  equation _ := X 0
  unitValue := Fin.elim0

/-- Use a single coordinate as the sole unit condition for Theorem 8.6 descent of invertibility. -/
private def scalarUnitChart : PolynomialEvaluationChart k where
  coordinateCount := 1
  equationCount := 0
  unitCount := 1
  equation := Fin.elim0
  unitValue _ := X 0

/-- An original global section that vanishes on the actual cover
vanishes on the base. -/
theorem section_zero_of_fppf (a : Γ(T.left, ⊤))
    (h : ∀ i, (cover.f i).appTop.hom a = 0) : a = 0 := by
  have point := (scalarZeroChart (k := k)).pointCondition_of_fppf T cover (fun _ => a) (by
    intro i
    letI : Algebra k Γ(cover.X i, ⊤) := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    constructor
    · intro _
      change aeval (fun _ : Fin 1 => (cover.f i).appTop.hom a) (X 0) = 0
      rw [aeval_X]
      exact h i
    · intro j
      exact Fin.elim0 (show Fin 0 from j))
  letI := SHIGURE.globalSectionsAlgebra T
  have zero := point.1 (0 : Fin 1)
  change aeval (fun _ : Fin 1 => a) (X 0) = 0 at zero
  rwa [aeval_X] at zero

/-- A section that is invertible on the actual cover
is invertible in the original ring of sections. -/
theorem section_unit_of_fppf (a : Γ(T.left, ⊤))
    (h : ∀ i, IsUnit ((cover.f i).appTop.hom a)) : IsUnit a := by
  have point := (scalarUnitChart (k := k)).pointCondition_of_fppf T cover (fun _ => a) (by
    intro i
    letI : Algebra k Γ(cover.X i, ⊤) := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    constructor
    · intro j
      exact Fin.elim0 (show Fin 0 from j)
    · intro _
      change IsUnit (aeval (fun _ : Fin 1 => (cover.f i).appTop.hom a) (X 0))
      rw [aeval_X]
      exact h i)
  letI := SHIGURE.globalSectionsAlgebra T
  have unit := point.2 (0 : Fin 1)
  change IsUnit (aeval (fun _ : Fin 1 => a) (X 0)) at unit
  rwa [aeval_X] at unit

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
