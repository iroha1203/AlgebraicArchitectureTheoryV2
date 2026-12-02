import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber
import Mathlib.CategoryTheory.SingleObj

/-! # Distinct comparison loops above the zero-coordinate chart -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ZeroCoordinate

/-- The empty family of integer polynomials used for all five index sets. -/
def emptyPolynomial : Fin 0 → MvPolynomial (Fin 0) ℤ := Fin.elim0

/-- The unique unconditioned coordinate array in the example. -/
abbrev Coordinates := BasePoint emptyPolynomial ℤ

/-- Integer loops are the independent comparisons on the unique coordinate array. -/
local instance comparisonGroupoid : Groupoid Coordinates :=
  InducedCategory.groupoid (SingleObj (Multiplicative ℤ))
    (fun _ : Coordinates => SingleObj.star (Multiplicative ℤ))

/-- The example records a fixed singleton endpoint at every original chart object. -/
def singletonEndpoint : Coordinates ⥤ Discrete Unit := (Functor.const _).obj ⟨()⟩

/-- The fixed singleton endpoint adds a unique identification and preserves every integer loop. -/
def originalEndpointEquivalence : Coordinates ≌ EndpointFiber singletonEndpoint (Discrete.mk ()) := by
  let F : Coordinates ⥤ EndpointFiber singletonEndpoint (Discrete.mk ()) :=
    { obj := fun x => endpointFiberObj singletonEndpoint _ x (Iso.refl _)
      map := fun h => endpointFiberHom singletonEndpoint _ h (Subsingleton.elim _ _)
      map_id := fun _ => CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
      map_comp := fun _ _ => CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _) }
  let ff : F.FullyFaithful :=
    { preimage := fun h => h.fst
      map_preimage := fun _ => CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
      preimage_map := fun _ => rfl }
  letI : F.IsEquivalence :=
    { full := ff.full
      faithful := ff.faithful
      essSurj := ⟨fun x => ⟨x.fst, ⟨CategoricalPullback.mkIso (Iso.refl _)
        (eqToIso (Subsingleton.elim _ _)) (Subsingleton.elim _ _)⟩⟩⟩ }
  exact F.asEquivalence

/-- The empty value vector is the evaluation at each fixed endpoint record. -/
def semanticEvaluation : EndpointFiber singletonEndpoint (Discrete.mk ()) ⥤ Discrete (Fin 0 → ℤ) :=
  (Functor.const _).obj (Discrete.mk Fin.elim0)

/-- Every coordinate tuple in the empty chart coincides with the empty tuple. -/
theorem uniqueCoordinates (x y : Coordinates) : x = y :=
  Subtype.ext (funext fun i => i.elim0)

/-- The loops indexed by zero and one remain distinct in Equation (8.1) over
the sole coordinate point, even after its endpoint and evaluation witnesses are fixed. -/
theorem distinctConditionalLoops :
    ∃ x : ConditionalFiber singletonEndpoint (Discrete.mk ()) semanticEvaluation
        (valueLocus emptyPolynomial emptyPolynomial ℤ), ∃ h₀ h₁ : x ⟶ x, h₀ ≠ h₁ := by
  let E := polynomialConditionalEndpointEquivalence emptyPolynomial emptyPolynomial
    emptyPolynomial emptyPolynomial originalEndpointEquivalence semanticEvaluation
    (fun _ => funext fun i => i.elim0)
  let x : ChartPointGroupoid (S := ℤ) emptyPolynomial emptyPolynomial emptyPolynomial emptyPolynomial :=
    (⟨Fin.elim0, (pullback_pointCondition _ _ _ _ _).mpr
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩ :
      (pullback emptyPolynomial emptyPolynomial emptyPolynomial emptyPolynomial).Point (R := ℤ))
  let h (i : ℤ) : x ⟶ x := InducedCategory.homMk ⟨Multiplicative.ofAdd i⟩
  refine ⟨E.functor.obj x, E.functor.map (h 0), E.functor.map (h 1), ?_⟩
  intro eq
  have underlying : h 0 = h 1 := E.functor.map_injective eq
  have bad : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg (fun k : x ⟶ x => k.hom.hom) underlying
  exact (by decide : Multiplicative.ofAdd (0 : ℤ) ≠ Multiplicative.ofAdd (1 : ℤ)) bad

end ZeroCoordinate

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
