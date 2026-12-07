import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficient

/-! # Coefficient change on the original generated condition-chart points

The coefficient map acts directly on the candidate coefficient point and
every matrix coordinate. This gives independent comparison formulas for the
original diagram and its polynomial value.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialTotalTerminals
  PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U] [Algebra R S] [Algebra R U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- Map the original candidate coefficient point and both endpoint matrices
while retaining the original translation and external theory isomorphism. -/
def chartCoefficientPoint (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    ChartPoint (R := R) (S := U) P Q same edge side a := by
  rcases x with ⟨i, τ, f, z⟩
  let v := originalVertexFromShape P Q same i (selectedVertex Q edge side)
  let B := theoryFixedModel (P i) v a.of τ
  let A := BaseRing (R := R) (P i)
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : Algebra A U := (b.comp f).toRingHom.toAlgebra
  let g : S →ₐ[A] U := ⟨b.toRingHom, fun _ => rfl⟩
  exact ⟨i, τ, b.comp f, (chart (R := R) (P i) v B.1 B.2).mapPoint g z⟩

variable {q : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)

/-- The direct coefficient action on the generated whole chart transports
every polynomial value, retaining all original theory components. -/
theorem chartCoefficientPoint_value (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    chartValue (S := U) P Q same edge side a polynomials (chartCoefficientPoint P Q same edge side a b x) =
      fun j => b (chartValue (S := S) P Q same edge side a polynomials x j) := by
  rcases x with ⟨i, τ, f, z⟩
  let A := BaseRing (R := R) (P i)
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : Algebra A U := (b.comp f).toRingHom.toAlgebra
  let g : S →ₐ[A] U := ⟨b.toRingHom, fun _ => rfl⟩
  funext j
  exact (MvPolynomial.comp_aeval_apply z.val g (polynomials i τ j)).symm

/-- The independently applied chart action and the normalized endpoint
transport read the same whole original coefficient-changed diagram. -/
theorem chartCoefficientPoint_originalDiagram (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    (chartEndpointObjectEquiv (S := U) P Q same T edge side a
      (chartCoefficientPoint P Q same edge side a b x)).fst =
        ((endpointCoefficientFunctor P Q same T edge side a b).obj
          (chartEndpointObjectEquiv (S := S) P Q same T edge side a x)).fst := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  rcases x with ⟨i, τ, f, z⟩
  let y : IndexedSemanticDiagram P (R := S) := ⟨i, semanticPointEquiv (R := R) (P i) f⟩
  change (⟨i, semanticPointEquiv (R := R) (P i) (b.comp f)⟩ : IndexedSemanticDiagram P (R := U)) =
    ⟨i, fiberObject P (b.restrictScalars k) y⟩
  rw [fiberObject_eq]
  exact congrArg (fun D : SemanticDiagram (P i) U => (⟨i, D⟩ : IndexedSemanticDiagram P (R := U)))
    (ringPointSemanticEquiv_natural (P i) (b.restrictScalars k) (ringPointEquiv (R := R) (P i) f)).symm

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
