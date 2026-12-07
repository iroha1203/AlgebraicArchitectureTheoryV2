import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # Finite conditions and native naturality on the original affine components -/

universe u e
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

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

private def scalarPullbackPointEquiv {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algRS : Algebra R S] {q s t : ℕ}
    (C : PolynomialEvaluationChart A) (noUnits : C.unitCount = 0)
    (evaluation : Fin q → MvPolynomial (Fin C.coordinateCount) A)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (f : A →ₐ[R] S) :
    letI : Algebra A S := f.toRingHom.toAlgebra
    (PolynomialEvaluationChart.pullback C.equation evaluation
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j))).Point (R := S) ≃
    {z : C.Point (R := S) // (fun j => MvPolynomial.aeval z.val (evaluation j)) ∈
      @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS} := by
  letI : Algebra A S := f.toRingHom.toAlgebra
  have commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S :=
    RingHom.ext (fun r => f.commutes r)
  exact {
    toFun := fun x => by
      have h := (PolynomialEvaluationChart.pullback_pointCondition C.equation evaluation
        (fun j => MvPolynomial.map (algebraMap R A) (equations j))
        (fun j => MvPolynomial.map (algebraMap R A) (units j)) x.val).mp x.property
      exact ⟨⟨x.val,⟨h.1,fun j => Fin.elim0 (Fin.cast noUnits j)⟩⟩,
        (scalar_valueLocus commutes equations units _).mp h.2⟩
    invFun := fun x =>
      ⟨x.val.val,(PolynomialEvaluationChart.pullback_pointCondition C.equation evaluation
        (fun j => MvPolynomial.map (algebraMap R A) (equations j))
        (fun j => MvPolynomial.map (algebraMap R A) (units j)) x.val.val).mpr
          ⟨x.val.property.1,(scalar_valueLocus commutes equations units _).mpr x.property⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

/-- Each original i/theory component has its ordinary finite equality/unit
chart. The original candidate equations and inverse variables remain in its
coefficient ring and base equations; no global finiteness of theory indices is asserted. -/
def componentConditionalChart (i : I)
    (τ : diagramPolynomialTheory (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) :
    PolynomialEvaluationChart (BaseRing (R := R) (P i)) :=
  FinitePolynomialEndpointEvaluation.conditionalChart (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side))
    (theoryFixedModel (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).1
    (theoryFixedModel (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).2
    (polynomials i τ)
    (fun j => MvPolynomial.map (algebraMap R (BaseRing (R := R) (P i))) (equations j))
    (fun j => MvPolynomial.map (algebraMap R (BaseRing (R := R) (P i))) (units j))

/-- The original common-R finite conditions agree with their scalar
extensions to each component, because its coefficient point is an R-algebra map. -/
def componentFinitePointEquiv (i : I)
    (τ : diagramPolynomialTheory (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base)
    (f : BaseRing (R := R) (P i) →ₐ[R] S) :
    letI : Algebra (BaseRing (R := R) (P i)) S := f.toRingHom.toAlgebra
    (componentConditionalChart P Q same edge side a polynomials equations units i τ).Point (R := S) ≃
      {z : RelativePoint (R := R) (S := S) (P i)
        (originalVertexFromShape P Q same i (selectedVertex Q edge side))
        (theoryFixedModel (P i)
          (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).1
        (theoryFixedModel (P i)
          (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).2 f //
        chartValue (S := S) P Q same edge side a polynomials ⟨i,τ,f,z⟩ ∈
          PolynomialEvaluationChart.valueLocus equations units S} := by
  letI : Algebra (BaseRing (R := R) (P i)) S := f.toRingHom.toAlgebra
  let v := originalVertexFromShape P Q same i (selectedVertex Q edge side)
  let B := theoryFixedModel (P i) v a.of τ
  exact @scalarPullbackPointEquiv
    R (BaseRing (R := R) (P i)) S
    inferInstance (inferInstance : CommRing (BaseRing (R := R) (P i))) inferInstance
    (inferInstance : Algebra R (BaseRing (R := R) (P i)))
    (inferInstance : Algebra R S) q s t
    (chart (R := R) (P i) v B.1 B.2) rfl
    (polynomials i τ) equations units f

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
