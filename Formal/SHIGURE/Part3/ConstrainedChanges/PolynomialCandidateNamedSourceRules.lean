import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSource
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # Actual polynomial rules of the original named source -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource

open SHIGURE CategoryTheory PolynomialRules

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable (S : NamedSource V k) (c : k →+* R)

/-- An ambient comparison acts on every literal named operation and native quantity. -/
def comparisonAt {A B : SemanticData V.signature R} (g : SemanticComparison A B)
    (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    namedStructure (v := v) (T := T) S.charts.declared S.geometry.native c A ≅
      namedStructure (v := v) (T := T) S.charts.declared S.geometry.native c B where
  hom := namedComparisonMap (v := v) (T := T) S.charts.declared S.geometry.native c g
  inv := namedComparisonMap (v := v) (T := T) S.charts.declared S.geometry.native c g.symm
  hom_inv_id := by
    apply StructureMap.ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (g.onCarrier (S := T) s.down.val).symm_apply_apply x
  inv_hom_id := by
    apply StructureMap.ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (g.onCarrier (S := T) s.down.val).apply_symm_apply x

/-- Independent structural conditions on the original source, including
its exact named Laws, fixed declarations and references. -/
def SourceStructureHolds (A : SemanticData V.signature R) : Prop :=
  S.coordinateDisplay.StructureHolds c A ∧
    NamedReferencesHold S.charts.declared S.geometry.native S.geometry.referenceValue
      S.geometry.referenceParameters c A ∧
    S.geometry.prescribedCoefficients.Holds c A ∧
    ∀ (i : Fin S.namedLawCount) (T : Type u) [CommRing T] [Algebra R T],
      (S.namedLaw i).law.Holds (namedStructure (T := T) S.charts.declared S.geometry.native c A)

/-- All structural rows of the same presentation detect the independent
conditions of the original source. -/
theorem admissible_iff_sourceStructure (A : SemanticData V.signature R) :
    SemanticAdmissible S.presentation c A ↔
      S.SourceStructureHolds c A ∧ S.coordinateDisplay.base.Additional c A := by
  change SemanticAdmissible (S.realizationPresentation.appendEquations S.namedRow) c A ↔ _
  rw [Presentation.semanticAdmissible_append_iff, S.realization_semantic_iff,
    S.coordinateDisplay.semantic_iff_structure]
  constructor
  · rintro ⟨⟨⟨coordinate, extra⟩, reference, prescribed⟩, named⟩
    exact ⟨⟨coordinate, reference, prescribed, fun i =>
      ((S.namedLaw i).rows_iff c A).mp (fun j => named ⟨i, j⟩)⟩, extra⟩
  · rintro ⟨⟨coordinate, reference, prescribed, named⟩, extra⟩
    exact ⟨⟨⟨coordinate, extra⟩, reference, prescribed⟩, fun i =>
      ((S.namedLaw i.1).rows_iff c A).mpr (named i.1) i.2⟩

/-- An actual ambient comparison preserves the structural conditions.
Its target already has the prescribed coefficients, and the same comparison
preserves all remaining source declarations. -/
theorem sourceStructure_of_comparison {A B : SemanticObject S.presentation.comparisonAmbient c}
    (g : A ⟶ B) (h : S.SourceStructureHolds c A.val) : S.SourceStructureHolds c B.val := by
  have coordinate := S.coordinateDisplay.structure_of_comparison c
    (A := A.raw) (B := B.raw) g h.1
  have refs := h.2.1
  refine ⟨coordinate, ⟨coordinate.1.referenceAndShared.1,
    referenceParametersHold_of_comparison S.geometry.referenceParameters c g refs.parameter,
    referenceChartsHold_of_comparison S.charts.declared g refs.chart,
    referenceNativeComponentsHold_of_comparison S.geometry.native S.geometry.referenceValue c g refs.nativeComponent⟩,
    S.prescribed_of_ambient c B, ?_⟩
  intro i T _ _
  exact Structure.law_holds_of_iso (S.comparisonAt c g (S.namedLawVertex i) T) (h.2.2.2 i T)

/-- The only external invariance premise concerns the additional tests,
compared on endpoints satisfying the full original structural conditions. -/
def SourceAdditionalInvariant : Prop :=
  ∀ (A B : SemanticObject S.presentation.comparisonAmbient c),
    S.SourceStructureHolds c A.val → S.SourceStructureHolds c B.val → (A ⟶ B) →
      (S.coordinateDisplay.base.Additional c A.val ↔ S.coordinateDisplay.base.Additional c B.val)

/-- The original input produces the actual locally sound, invariant rule
system and evaluation equivalence, with its full comparison groupoid. -/
theorem generated_source_evaluation (extra : S.SourceAdditionalInvariant c) :
    LocallySound (data S.presentation c) (predicates S.presentation c) ∧
    ComparisonInvariant (data S.presentation c) (predicates S.presentation c) ∧
    (actualEvaluation S.presentation c).IsEquivalence := by
  refine ⟨locallySound S.presentation c, ?_, ?_⟩
  · have transport : ∀ {A B : SemanticObject S.presentation.comparisonAmbient c}, (A ⟶ B) →
        SemanticAdmissible S.presentation c A.val → SemanticAdmissible S.presentation c B.val := by
      intro A B g h
      obtain ⟨ha, he⟩ := (S.admissible_iff_sourceStructure c A.val).mp h
      have hb := S.sourceStructure_of_comparison c g ha
      exact (S.admissible_iff_sourceStructure c B.val).mpr ⟨hb, (extra A B ha hb g).mp he⟩
    intro A B g
    exact ⟨transport g, transport (Groupoid.inv g)⟩
  · change (actualEquivalence S.presentation c).functor.IsEquivalence
    infer_instance

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource
