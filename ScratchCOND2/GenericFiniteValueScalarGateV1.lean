import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

universe u e
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
open CategoryTheory MvPolynomial

private theorem aeval_map_coefficients {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {ι : Type e}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (x : ι → S) (p : MvPolynomial ι R) :
    MvPolynomial.aeval x (MvPolynomial.map (algebraMap R A) p) =
      MvPolynomial.aeval x p := by
  change MvPolynomial.eval₂ (algebraMap A S) x (MvPolynomial.map (algebraMap R A) p) =
    MvPolynomial.eval₂ (algebraMap R S) x p
  rw [MvPolynomial.eval₂_map, commutes]

private theorem scalar_valueLocus {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {q s t : ℕ}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (y : Fin q → S) :
    y ∈ @PolynomialEvaluationChart.valueLocus A ringA q s t
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j)) S ringS algAS ↔
    y ∈ @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS := by
  change ((∀ j, MvPolynomial.aeval y (MvPolynomial.map (algebraMap R A) (equations j)) = 0) ∧
    ∀ j, IsUnit (MvPolynomial.aeval y (MvPolynomial.map (algebraMap R A) (units j)))) ↔
    ((∀ j, MvPolynomial.aeval y (equations j) = 0) ∧ ∀ j, IsUnit (MvPolynomial.aeval y (units j)))
  simp only [aeval_map_coefficients commutes]

private def scalarValueEquiv {R A S : Type u} {X : Type*}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {q s t : ℕ}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (value : X → Fin q → S) :
    {z : X // value z ∈ @PolynomialEvaluationChart.valueLocus A ringA q s t
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j)) S ringS algAS} ≃
    {z : X // value z ∈ @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS} :=
  Equiv.subtypeEquivRight (fun z =>
    @scalar_valueLocus R A S ringR ringA ringS algRA algAS algRS q s t
      commutes equations units (value z))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
