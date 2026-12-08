import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe

/-! # The independent gated evaluator keeps the complete given identification -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k))) (gate : IndependentLawfulGate J T)
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left))) (n : ℕ)
    (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.obj i)
    (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).rank i (name i) = n)
    {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
    (coeff : K →+* Γ(T.left, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j)

/-- Forgetting the gate proof evaluates the same independent record with
literally the same whole fixed identification. -/
theorem gatedIndependentIndexedProbe_readout :
    letI := independentLawfulGroupoid J T
    ∀ x : RecordEndpointFiber (gatedIndependentIndexedEdge J T gate edge) side fixed,
      ((gatedIndependentIndexedProbe J T gate edge side fixed n name arity
        forward reverse coeff polynomial nameAction).obj x).as =
      ((independentIndexedFixedProbeEvaluation J (readIndependentLawfulObjects (P := P) T)
        edge side fixed n name arity forward reverse coeff polynomial nameAction).obj
        ⟨x.fst.obj, x.snd, x.iso⟩).as := by
  letI := independentLawfulGroupoid J T
  intro x
  let read := readIndependentLawfulObjects (P := P) T
  let F := markedIndexedEdgeReadout (ofIndependentDiagrams (alignment := same) read)
    J.theory (independentNamedPins J read) edge
  let p := side.functor (TotalCategory (sheafPolynomialDiagramSemantics T.left))
  let j : ObjectProperty.FullSubcategory gate ⥤ (Σ i, IndependentLawfulObjects (P := P) T i) :=
    @ObjectProperty.ι _ (independentLawfulGroupoid J T).toCategory gate
  let comparison := (Functor.associator j F p).symm ≪≫ (Functor.rightUnitor ((j ⋙ F) ⋙ p)).symm
  let E := independentIndexedFixedProbeEvaluation J read edge side fixed n name arity
    forward reverse coeff polynomial nameAction
  have alpha : comparison.app x.fst ≪≫ (𝟭 _).mapIso x.iso ≪≫ Iso.refl fixed = x.iso := by
    apply Iso.ext
    change (𝟙 _ ≫ 𝟙 _) ≫ x.iso.hom ≫ 𝟙 _ = x.iso.hom
    simp only [Category.id_comp, Category.comp_id]
  change (E.obj ⟨x.fst.obj, x.snd, comparison.app x.fst ≪≫ (𝟭 _).mapIso x.iso ≪≫
    Iso.refl fixed⟩).as = (E.obj ⟨x.fst.obj, x.snd, x.iso⟩).as
  rw [alpha]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
