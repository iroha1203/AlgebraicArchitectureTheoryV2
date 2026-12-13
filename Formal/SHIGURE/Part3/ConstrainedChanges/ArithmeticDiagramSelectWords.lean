import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectionChange
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # Selecting arithmetic Laws on the indexed syntax of Theorem 8.6

## Implementation notes

For a change of Law names the coefficient variables and the matrix
coordinates stay fixed. The inverse of an equivalence may only recover
an isomorphic object at another translation index. Instead we quote the
actual selected coefficient arrays at their original index, then recover
each arrow with these prescribed endpoints by full faithfulness. For the
subsequent change of primitive declarations, `restrictWords` uses the original
typed tree substitution on the smaller signature.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialSupportedTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)
  {S : Type u} [CommRing S] [Algebra k S]
  (K : ∀ i v, Set ((L i).Name v))

/-- Lift each arrow through the Hom bijection at the prescribed endpoints.
The equality of functors includes every original comparison. -/
private def exactLift {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ E) (G : D ⥤ E) (h : G.FullyFaithful)
    (q : E → D) (e : ∀ x, G.obj (q x) = x) :
    { W : C ⥤ D // W ⋙ G = F } := by
  letI : G.Faithful := h.faithful
  let obj := fun x => q (F.obj x)
  let map : ∀ {x y}, (x ⟶ y) → (obj x ⟶ obj y) :=
    fun {x y} f => h.preimage (eqToHom (e (F.obj x)) ≫ F.map f ≫ eqToHom (e (F.obj y)).symm)
  have hm : ∀ {x y} {f : x ⟶ y}, HEq (G.map (map f)) (F.map f) := by
    intro x y f
    dsimp only [map]
    rw [Functor.FullyFaithful.map_preimage]
    exact (conj_eqToHom_iff_heq _ _ (e (F.obj x)) (e (F.obj y))).1 rfl
  exact ⟨Functor.Faithful.div F G obj (fun x => e (F.obj x)) (@map) (@hm),
    Functor.hext (fun x => e (F.obj x)) (@hm)⟩

/-- Evaluate, drop the unselected names, and quote the result itself. -/
private def selectedLift :
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    { W : SyntaxGroupoid (indexedDiagramPresentation (fun i => (L i).compile) R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation (fun i => ((L i).select (K i)).compile) R) //
      W ⋙ indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) =
      indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K } := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact exactLift (indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K)
    (indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T))
    (indexedDiagramEvaluationFullyFaithful (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T))
    (fun D => indexedDiagramSyntaxObject (fun i => ((L i).select (K i)).compile) R
      (indexedSemanticCandidate (R := R) (fun i => ((L i).select (K i)).compile) D))
    (indexedDiagramSyntaxObject_toCandidate (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T))

/-- Select Law names on whole words with the prescribed translation index. -/
def selectWords :
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    SyntaxGroupoid (indexedDiagramPresentation (fun i => (L i).compile) R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation (fun i => ((L i).select (K i)).compile) R) := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact (selectedLift (R := R) L T K).val

/-- Evaluation recovers the actual selected objects and comparisons, including
the index arrow and every vertex map, by equality of functors. -/
theorem selectWords_exact :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K =
    selectWords (R := R) L T K ⋙
      indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact (selectedLift (R := R) L T K).property.symm

/-- Use the exact equality in the naturality squares of Theorem 8.6. -/
def selectWordsEvaluation :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K ≅
    selectWords (R := R) L T K ⋙
      indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact eqToIso (selectWords_exact (R := R) L T K)

end SHIGURE.ConstrainedChanges.DiagramLaws
