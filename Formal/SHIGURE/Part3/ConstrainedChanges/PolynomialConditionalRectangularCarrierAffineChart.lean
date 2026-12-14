import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRectangularCarrierInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart

/-! # The actual affine chart of original rectangular carrier identifications -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies
open SHIGURE.ConstrainedChanges
open scoped BigOperators

variable {R : Type u} [CommRing R] (m n : ℕ)

/-- Index both square products separately to impose the inverse laws of Corollary 8.9 for
independent carrier ranks. -/
private abbrev InverseSlots := (Fin m × Fin m) ⊕ (Fin n × Fin n)

/-- Enumerate both original arrays, keeping their independent row and column types. -/
def rectangularCarrierChartEnumeration :
    EndpointProbeChartSlots m n ≃ Fin (Fintype.card (EndpointProbeChartSlots m n)) :=
  Fintype.equivFin (EndpointProbeChartSlots m n)

/-- Read the first block of chart coordinates as the forward map between the two prescribed frames
of Corollary 8.9. -/
private def chartForward (x : EndpointProbeChartSlots m n → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of (fun i j => x (.inl (i, j)))

/-- Use the second block with reversed dimensions for the inverse identification required by
Corollary 8.9. -/
private def chartInverse (x : EndpointProbeChartSlots m n → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of (fun i j => x (.inr (i, j)))

/-- Subtract the appropriate identity entry from each matrix product to impose both inverse laws in
the chart of Corollary 8.9. -/
private def inverseResidual (r : InverseSlots m n) :
    MvPolynomial (Fin (Fintype.card (EndpointProbeChartSlots m n))) R :=
  let X := MvPolynomial.X ∘ rectangularCarrierChartEnumeration m n
  match r with
  | .inl (i, j) => (∑ h, X (.inr (i, h)) * X (.inl (h, j))) - (if i = j then 1 else 0)
  | .inr (i, j) => (∑ h, X (.inl (i, h)) * X (.inr (h, j))) - (if i = j then 1 else 0)

/-- Impose both inverse products on the original independent rectangular arrays. -/
def rectangularCarrierChart : PolynomialEvaluationChart R where
  coordinateCount := Fintype.card (EndpointProbeChartSlots m n)
  equationCount := Fintype.card (InverseSlots m n)
  unitCount := 0
  equation := inverseResidual m n ∘ (Fintype.equivFin (InverseSlots m n)).symm
  unitValue := Fin.elim0

/-- Decode vanishing of the enumerated residuals as the two inverse laws needed to recover an
endpoint in Corollary 8.9. -/
private theorem rectangularCarrierPointCondition (x : Fin (Fintype.card (EndpointProbeChartSlots m n)) → R) :
    (rectangularCarrierChart (R := R) m n).PointCondition x ↔
      let z := x ∘ rectangularCarrierChartEnumeration m n
      chartInverse m n z * chartForward m n z = 1 ∧ chartForward m n z * chartInverse m n z = 1 := by
  classical
  let e := Fintype.equivFin (InverseSlots m n)
  let residual : InverseSlots m n → Prop := fun key =>
    MvPolynomial.aeval (R := R) (S₁ := R) x (inverseResidual (R := R) m n key) = (0 : R)
  have tests : (∀ j : Fin (Fintype.card (InverseSlots m n)), residual (e.symm j)) ↔
      ∀ key : InverseSlots m n, residual key :=
    (e.symm.surjective.forall (p := residual)).symm
  change ((∀ j : Fin (Fintype.card (InverseSlots m n)), residual (e.symm j)) ∧
    (∀ j : Fin 0, IsUnit (MvPolynomial.aeval x ((rectangularCarrierChart (R := R) m n).unitValue j)))) ↔ _
  rw [and_iff_left (fun j => Fin.elim0 j), tests]
  let z : EndpointProbeChartSlots m n → R := x ∘ rectangularCarrierChartEnumeration m n
  have leftEntry (i j : Fin m) : residual (.inl (i, j)) ↔
      (chartInverse m n z * chartForward m n z) i j = (1 : Matrix (Fin m) (Fin m) R) i j := by
    by_cases same : i = j <;>
      simp only [residual, inverseResidual, Function.comp_apply, same, if_true, if_false,
        map_sub, map_sum, map_mul, MvPolynomial.aeval_X, map_one, map_zero, sub_eq_zero,
        chartInverse, chartForward, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, z]
  have rightEntry (i j : Fin n) : residual (.inr (i, j)) ↔
      (chartForward m n z * chartInverse m n z) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
    by_cases same : i = j <;>
      simp only [residual, inverseResidual, Function.comp_apply, same, if_true, if_false,
        map_sub, map_sum, map_mul, MvPolynomial.aeval_X, map_one, map_zero, sub_eq_zero,
        chartInverse, chartForward, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, z]
  constructor
  · intro h
    constructor
    · ext i j
      exact (leftEntry i j).mp (h (.inl (i, j)))
    · ext i j
      exact (rightEntry i j).mp (h (.inr (i, j)))
  · intro h key
    rcases key with ⟨i, j⟩ | ⟨i, j⟩
    · exact (leftEntry i j).mpr (congrFun (congrFun h.1 i) j)
    · exact (rightEntry i j).mpr (congrFun (congrFun h.2 i) j)

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
  (source : Marked.freeModuleSheaf X m ≅ M) (target : Marked.freeModuleSheaf X n ≅ N)

/-- All points of the rectangular chart are the original module-sheaf
identifications. Both inverse laws and every original matrix coordinate survive. -/
def rectangularCarrierChartPointEquiv :
    (rectangularCarrierChart (R := Γ(X, ⊤)) m n).Point (R := Γ(X, ⊤)) ≃ (M ≅ N) where
  toFun x :=
    let z := x.val ∘ rectangularCarrierChartEnumeration m n
    let h := (rectangularCarrierPointCondition m n x.val).mp x.property
    isoOfRectangularMatrices source target (chartForward m n z) (chartInverse m n z) h.1 h.2
  invFun α :=
    let e := rectangularCarrierChartEnumeration m n
    let z := endpointProbeChartCoordinates source target α
    ⟨z ∘ e.symm, (rectangularCarrierPointCondition m n _).mpr (by
      have coordinates : (z ∘ e.symm) ∘ e = z := by
        funext key
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [coordinates]
      exact framedIsoMatrixInverse source target α)⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    let e := rectangularCarrierChartEnumeration m n
    let z := x.val ∘ e
    let h := (rectangularCarrierPointCondition m n x.val).mp x.property
    have coords := isoOfRectangularMatrices_coordinates source target
      (chartForward m n z) (chartInverse m n z) h.1 h.2
    have entries (key : EndpointProbeChartSlots m n) :
        Sum.elim (fun ij => chartForward m n z ij.1 ij.2)
          (fun ij => chartInverse m n z ij.1 ij.2) key = z key := by
      cases key <;> rfl
    exact ((congrFun coords (e.symm j)).trans (entries (e.symm j))).trans
      (congrArg x.val (e.apply_symm_apply j))
  right_inv α := by
    apply Iso.ext
    let e := rectangularCarrierChartEnumeration m n
    apply (freeChartLinearMapMatrixEquiv source target).injective
    change freeChartLinearMapMatrixEquiv source target
      ((freeChartLinearMapMatrixEquiv source target).symm
        (chartForward m n ((endpointProbeChartCoordinates source target α ∘ e.symm) ∘ e))) = _
    rw [Equiv.apply_symm_apply]
    ext i j
    change endpointProbeChartCoordinates source target α (e.symm (e (.inl (i, j)))) = _
    rw [e.symm_apply_apply]
    rfl

/-- The point equivalence computes the actual two coordinate arrays, for use
when forming polynomial conditions on the original carrier identification. -/
theorem rectangularCarrierChartPointEquiv_coordinates
    (x : (rectangularCarrierChart (R := Γ(X, ⊤)) m n).Point (R := Γ(X, ⊤))) :
    endpointProbeChartCoordinates source target (rectangularCarrierChartPointEquiv source target x) =
      x.val ∘ rectangularCarrierChartEnumeration m n := by
  let z := x.val ∘ rectangularCarrierChartEnumeration m n
  let h := (rectangularCarrierPointCondition m n x.val).mp x.property
  refine (isoOfRectangularMatrices_coordinates source target
    (chartForward m n z) (chartInverse m n z) h.1 h.2).trans ?_
  funext key
  cases key <;> rfl

end SHIGURE.PolynomialRealizations
