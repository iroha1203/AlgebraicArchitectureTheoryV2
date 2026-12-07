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

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointEvaluation

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)
  [Algebra (BaseRing (R := R) P) S] [Algebra (BaseRing (R := R) P) U]

local instance relationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
local instance partialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
local instance sourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
local instance targetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- The actual native coefficient functor carries every full rectangular
forward matrix to the native matrix of the same coordinate specialization. -/
theorem pointIso_hom_coefficient_natural
    (f : S →ₐ[BaseRing (R := R) P] U) (x : (chart (R := R) P v n B).Point (R := S)) :
    (pointIso P v n B ((chart (R := R) P v n B).mapPoint f x)).hom.val.matrices =
      ((NaturalModels.coefficientChange (P.theory v) f.toRingHom).map
        (pointIso P v n B x).hom).val.matrices := by
  rw [pointIso_hom_matrices, NaturalModels.coefficientChange_map_matrices,
    pointIso_hom_matrices]
  rfl

/-- The same assertion retains every inverse entry, rather than proving
naturality only for one direction of the endpoint identification. -/
theorem pointIso_inv_coefficient_natural
    (f : S →ₐ[BaseRing (R := R) P] U) (x : (chart (R := R) P v n B).Point (R := S)) :
    (pointIso P v n B ((chart (R := R) P v n B).mapPoint f x)).inv.val.matrices =
      ((NaturalModels.coefficientChange (P.theory v) f.toRingHom).map
        (pointIso P v n B x).inv).val.matrices := by
  rw [pointIso_inv_matrices, NaturalModels.coefficientChange_map_matrices,
    pointIso_inv_matrices]
  rfl

/-- The native polynomial evaluation and its coordinate formula commute
with the same arbitrary test-algebra map. No flatness or positive-rank hypothesis occurs. -/
theorem nativeEvaluation_coefficient_natural {q : ℕ}
    (polynomials : Fin q → CoordinatePolynomial (R := R) P v n)
    (f : S →ₐ[BaseRing (R := R) P] U) (x : (chart (R := R) P v n B).Point (R := S)) :
    nativeEvaluation P v n B polynomials
      (pointIso P v n B ((chart (R := R) P v n B).mapPoint f x)) =
        fun j => f (nativeEvaluation P v n B polynomials (pointIso P v n B x) j) := by
  rw [nativeEvaluation_formula, nativeEvaluation_formula]
  funext j
  exact (MvPolynomial.comp_aeval_apply x.val f (polynomials j)).symm

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointEvaluation

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals DeclarationContext

variable {k R S S' : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing S']
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S] [Algebra k S']
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- Read the same independent original diagram from the full coordinate
fiber. Every external identification remains an object of the source groupoid. -/
def chartOriginalReadout :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ChartGroupoid (S := S) P Q same T edge side a ⥤ IndexedSemanticDiagram P (R := S) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
    CategoricalPullback.π₁
      (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      ((Functor.const (Discrete PUnit.{1})).obj (fixedAtTest (S := S) a))

variable
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The owning CAN1 supported-context/coefficient interchange is consumed
on the same generated chart and every original comparison. No naturality
square, comparison action, or completed interchange is supplied by the caller. -/
def chartContextCoefficientReadoutIso (A : IndexedContextInput P Q same T U)
    (b : S →ₐ[k] S') :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := S') P Q same T
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
    letI := indexedSemanticGroupoid (R := S') Cctx Q same (TCctx A)
    chartOriginalReadout (S := S) P Q same T edge side a ⋙
      (indexedSemanticCoefficientFunctor P Q same T b ⋙
        indexedSemanticContextFunctor (R := S') P Q same T U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport A) ≅
    chartOriginalReadout (S := S) P Q same T edge side a ⋙
      (indexedSemanticContextFunctor (R := S) P Q same T U trees closed fixedSorts
        fixedTotals fixedQuantities extraSupport unitSupport A ⋙
          indexedSemanticCoefficientFunctor Cctx Q same (TCctx A) b) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := S') P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx A)
  letI := indexedSemanticGroupoid (R := S') Cctx Q same (TCctx A)
  exact Functor.isoWhiskerLeft (chartOriginalReadout (S := S) P Q same T edge side a)
    (indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A b)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine


namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

private def subtypeFullObjectEquiv {X : Type*} [Category X] (p : ObjectProperty X) :
    {x : X // p x} ≃ p.FullSubcategory where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.obj,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

/-- Every original translation, every external theory component and every
original coefficient point labels its own finite f/g-chart point. -/
abbrev FiniteConditionalPoint :=
  Σ i : I, Σ τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base,
      Σ f : BaseRing (R := R) (P i) →ₐ[R] S,
        letI : Algebra (BaseRing (R := R) (P i)) S := f.toRingHom.toAlgebra
        (componentConditionalChart P Q same edge side a polynomials equations units i τ).Point (R := S)

/-- All componentwise finite equations and units select exactly the same
good coordinate tuples, with both object round trips. -/
def finiteConditionalPointEquiv :
    FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units ≃
      {x : ChartPoint (R := R) (S := S) P Q same edge side a //
        chartValue (S := S) P Q same edge side a polynomials x ∈
          PolynomialEvaluationChart.valueLocus equations units S} where
  toFun x := by
    rcases x with ⟨i,τ,f,z⟩
    let y := componentFinitePointEquiv (S := S) P Q same edge side a polynomials equations units i τ f z
    exact ⟨⟨i,τ,f,y.val⟩,y.property⟩
  invFun x := by
    rcases x with ⟨⟨i,τ,f,z⟩,h⟩
    exact ⟨i,τ,f,(componentFinitePointEquiv (S := S) P Q same edge side a
      polynomials equations units i τ f).symm ⟨z,h⟩⟩
  left_inv x := by
    rcases x with ⟨i,τ,f,z⟩
    exact congrArg (fun z => (⟨i,τ,f,z⟩ :
      FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units))
      ((componentFinitePointEquiv (S := S) P Q same edge side a polynomials equations units i τ f).symm_apply_apply z)
  right_inv x := by
    rcases x with ⟨⟨i,τ,f,z⟩,h⟩
    apply Subtype.ext
    exact congrArg (fun z => (⟨i,τ,f,z⟩ : ChartPoint (R := R) (S := S) P Q same edge side a))
      (congrArg Subtype.val
        ((componentFinitePointEquiv (S := S) P Q same edge side a polynomials equations units i τ f).apply_symm_apply ⟨z,h⟩))


end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
