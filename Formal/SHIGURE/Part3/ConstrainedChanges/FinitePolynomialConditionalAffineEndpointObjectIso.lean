import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineChartCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointTheoryTotalCoefficient

/-! # Forward identification of the original chart endpoint object

The chart object equivalence uses the actual diagram endpoint and its
owning equality with the endpoint of the selected component. The resulting
identification retains the full original external theory comparison.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialIndexedCoefficients PolynomialSupportedTerminals
  FinitePolynomialEndpointAbsolute FinitePolynomialCandidateBaseChange

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U] [Algebra R S] [Algebra R U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

/-- The source comparison of the native endpoint transport is the owning
vertex equality at the selected edge side. -/
theorem endpointCoefficientSourceEq (b : S →ₐ[k] U)
    (D : IndexedSemanticDiagram P (R := S)) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    ((FinitePolynomialConditional.endpoint (R := U) P Q same T edge side).obj
      ((indexedSemanticCoefficientFunctor P Q same T b).obj D)).of =
        (totalFunctor b.toRingHom).obj
          ((FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).obj D).of := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  cases side with
  | source => exact vertexEquality P Q same b D edge.1
  | target => exact vertexEquality P Q same b D edge.2.1

/-- Read the native source comparison of the transported endpoint in the
underlying total category. -/
theorem endpointCoefficientIso_at_object (b : S →ₐ[k] U)
    (D : IndexedSemanticDiagram P (R := S)) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    ((endpointCoefficientIso P Q same T edge side b).app D).hom.iso =
      eqToIso (endpointCoefficientSourceEq P Q same T edge side b D) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  cases side <;> rfl

/-- Equal endpoint records have the same total identification in their
possibly dependent source types. -/
private theorem endpointObjectIso_heq {C M : Type*} [Groupoid C] [Category M]
    {F : C ⥤ Core M} {a : Core M} {x y : EndpointFiber F a} (h : x = y) :
    HEq x.iso.hom.iso y.iso.hom.iso := by
  cases h
  rfl

variable (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R))) (i : I)

/-- Chart index for Construction 8.8. The common shape equality locates the chosen end of the
generating edge in the component presentation. -/
private abbrev componentVertex :=
  originalVertexFromShape P Q same i (selectedVertex Q edge side)

variable (τ : diagramPolynomialTheory (P i) (componentVertex P Q same edge side i) ≅ a.of.base)
  (f : BaseRing (R := R) (P i) →ₐ[R] S)
  (x : RelativePoint (P i) (componentVertex P Q same edge side i)
    (theoryFixedModel (P i) (componentVertex P Q same edge side i) a.of τ).1
    (theoryFixedModel (P i) (componentVertex P Q same edge side i) a.of τ).2 f)

omit [Algebra k R] [IsScalarTower k R S] in
/-- Decoding the original theory-fiber encoding of a whole identification
returns the same endpoint object and the given whole isomorphism. -/
private theorem wholeEndpointTheoryEquiv_symm_total
    (D : IndexedSemanticDiagram P (R := S))
    (α : letI := indexedSemanticGroupoid (R := S) P Q same T
      ((FinitePolynomialConditional.endpoint (R := S) P Q same T edge side).obj D).of ≅
        (fixedAtTest (S := S) a).of) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (wholeEndpointTheoryEquiv (R := S) P Q same T edge side (fixedAtTest (S := S) a)).symm
        ⟨D, endpointIsoByTheoryEquiv _ _ α⟩ =
      endpointFiberObj (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
        (fixedAtTest (S := S) a) D (Core.isoMk α) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  simp only [wholeEndpointTheoryEquiv, Equiv.symm_trans_apply,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
  rfl

/-- The actual chart endpoint identification is the component's whole
original identification preceded by the original endpoint object equality. -/
theorem chartEndpointObjectEquiv_component_iso :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (chartEndpointObjectEquiv (S := S) P Q same T edge side a ⟨i, τ, f, x⟩).iso.hom.iso =
      eqToIso (endpointObjectFormula (S := S) P Q same T edge side
        ⟨i, semanticPointEquiv (R := R) (P i) f⟩) ≪≫
      theoryPointTotalIso (P i) (componentVertex P Q same edge side i) a.of τ f x := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let D : IndexedSemanticDiagram P (R := S) := ⟨i, semanticPointEquiv (R := R) (P i) f⟩
  let e := eqToIso (endpointObjectFormula (S := S) P Q same T edge side D)
  let γ := (allTheoryPointEquiv (S := S) (P i) (componentVertex P Q same edge side i)
    a.of ⟨τ, f, x⟩).2
  let α := (Iso.isoCongrLeft e).symm γ
  have decoded : chartEndpointObjectEquiv (S := S) P Q same T edge side a ⟨i, τ, f, x⟩ =
      endpointFiberObj (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
        (fixedAtTest (S := S) a) D (Core.isoMk α) := by
    change (wholeEndpointTheoryEquiv (R := S) P Q same T edge side (fixedAtTest (S := S) a)).symm
      ⟨D, endpointIsoByTheoryEquiv _ _ α⟩ = _
    exact wholeEndpointTheoryEquiv_symm_total P Q same T edge side a D α
  have hα : (chartEndpointObjectEquiv (S := S) P Q same T edge side a ⟨i, τ, f, x⟩).iso.hom.iso =
      α := eq_of_heq (endpointObjectIso_heq decoded)
  exact hα.trans (by
    change e ≪≫ (γ ≪≫ (Iso.refl _).symm) = _
    simp only [e, γ, allTheoryPointEquiv_relative_iso, Iso.refl_symm, Iso.trans_refl])

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
