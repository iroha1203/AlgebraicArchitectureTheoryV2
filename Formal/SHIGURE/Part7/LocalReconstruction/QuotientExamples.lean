import Formal.SHIGURE.Part7.LocalReconstruction.QuotientMaps
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientCoefficients

/-! # Examples separating degree data, ambient data and membership

## Implementation notes

The zero section of the affine line has distinct ambient operations agreeing
on every solution over every algebra. One of the operations already satisfies
a degree-zero test, whereas the other has a nonzero linear coefficient. In
the second example the ideal changes under reduction modulo two, which shows
why a membership table is required to be forward compatible only.
-/

namespace SHIGURE.Reconstruction.Equation

open MvPolynomial

noncomputable section

/-- The named presentation of the zero section of the integral line. -/
abbrev origin : Presentation ℤ := ⟨1, Ideal.span {X 0}⟩

/-- The identity on the zero section admits a constant representative. -/
theorem origin_zero : (Graph.identity origin).Represents (fun _ => 0) := by
  intro i
  rw [Graph.pull_identity, AlgHom.id_apply, map_zero, eq_comm, origin.classOf_eq_zero]
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [hi]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The ambient identity represents exactly the same graph. -/
theorem origin_variable : (Graph.identity origin).Represents (fun j => X j) := by
  intro j
  rw [Graph.pull_identity, AlgHom.id_apply]

/-- The graph on solutions has a degree-zero representative. -/
theorem origin_hasBound : (Graph.identity origin).HasBound 0 :=
  ⟨_, origin_zero, fun _ => totalDegree_zero.le⟩

/-- A designated zero operation on the entire line with its restricted graph. -/
def originZero : Ambient origin origin :=
  ⟨Polynomial.Graph.readPolynomial (fun _ => 0), Graph.identity origin, by
    rw [Graph.factors_iff, Polynomial.Graph.polynomial_readPolynomial]
    exact origin_zero⟩

/-- A designated ambient identity with the very same restricted graph. -/
def originVariable : Ambient origin origin :=
  ⟨Polynomial.Graph.readPolynomial (fun j => X j), Graph.identity origin, by
    rw [Graph.factors_iff, Polynomial.Graph.polynomial_readPolynomial]
    exact origin_variable⟩

/-- Theorem 22.2a(3). Restriction alone loses the designated ambient operation,
even if the common restricted graph admits a representative of degree zero. -/
theorem origin_separates :
    originZero.restricted = originVariable.restricted ∧
    originVariable.restricted.HasBound 0 ∧
    (originZero.operation.polynomial (0 : Fin 1)).totalDegree = 0 ∧
    (originVariable.operation.polynomial (0 : Fin 1)).totalDegree = 1 ∧
    originZero ≠ originVariable := by
  have hz : (originZero.operation.polynomial (0 : Fin 1)).totalDegree = 0 := by
    rw [originZero, Polynomial.Graph.polynomial_readPolynomial, totalDegree_zero]
  have hv : (originVariable.operation.polynomial (0 : Fin 1)).totalDegree = 1 := by
    rw [originVariable, Polynomial.Graph.polynomial_readPolynomial, totalDegree_X]
  refine ⟨rfl, origin_hasBound, hz, hv, ?_⟩
  intro h
  rw [h, hv] at hz
  exact one_ne_zero hz

/-- In the integral equation `2x = 0`, restriction of the tuple `1` along the map
to `𝔽₂` can turn a rejected membership observation into an accepted one. -/
theorem twice_tables :
    let D := Domain.read Presentation.twice
    let x : Fin D.presentation.rank → ℤ := fun _ => 1
    ¬ D.membership.value ⟨CommAlgCat.of ℤ ℤ, x⟩ ∧
    D.membership.value ⟨CommAlgCat.of ℤ (ZMod 2), (Algebra.ofId ℤ (ZMod 2)) ∘ x⟩ :=
  Presentation.twice_membership

/-- The base change of the whole equation ideal to `𝔽₂` is zero. This calculation
also checks the nonflat case of the scalar-extension formula. -/
theorem twice_change :
    (Presentation.twice.change (algebraMap ℤ (ZMod 2))).ideal = ⊥ := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h' : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (σ := Fin 1)) h
  change Ideal.map (MvPolynomial.map (algebraMap ℤ (ZMod 2)))
    (Ideal.span {(2 : MvPolynomial (Fin 1) ℤ) * X 0}) = ⊥
  rw [Ideal.map_span, Set.image_singleton, map_mul, map_ofNat, h', zero_mul,
    Ideal.span_singleton_eq_bot]

end

end SHIGURE.Reconstruction.Equation
