import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafLocus

/-! # Matrix candidates with inverse records and all arithmetic sheaf Laws

## Implementation notes

The original whole comparison functor is surjective on objects before
restricting the loci. Lifting that functor uses all original arrows.
Choosing one atlas for each isomorphism class instead could lose the
original translation index of a given presentation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "D" => fun i => labels (L i) (d i)
local notation "G" => independentMarkedGroupoid J (fun i (x : {A : IndependentMarkedDiagram (P i) T // IndependentMarkedDiagram.OriginalRelations A}) => x)
local notation "H" => independentMarkedGroupoid (index L J) (fun i (x : {A : IndependentMarkedDiagram (compile (L i)) T // IndependentMarkedDiagram.OriginalRelations A}) => x)

/-- Lift the original comparison to matching full subcategories in
Theorem 8.6. Object surjectivity provides each required preimage. -/
private def onLoci {B E : Type*} [Category* B] [Category* E]
    (F : B ⥤ E) (ff : F.FullyFaithful) (s : Function.Surjective F.obj)
    (p : ObjectProperty B) (q : ObjectProperty E) (h : ∀ x, p x ↔ q (F.obj x)) :
    p.FullSubcategory ≌ q.FullSubcategory := by
  let M := p.ι ⋙ F
  let e : M.FullyFaithful := p.fullyFaithfulι.comp ff
  letI : M.Full := e.full
  letI : M.Faithful := e.faithful
  let N := q.lift M (fun x => (h x.obj).mp x.property)
  letI : N.EssSurj := by
    constructor
    rintro ⟨Y, hy⟩
    obtain ⟨X, rfl⟩ := s Y
    exact ⟨⟨X, (h X).mpr hy⟩, ⟨Iso.refl _⟩⟩
  letI : N.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact N.asEquivalence

/-- The admissible marked locus over the compiled arrays is the independent
sheaf locus over the original specification, with its original arrows. -/
def markedSheafEquivalence :
    letI := G
    letI := H
    (markedAtlasLocus (index L J) D).FullSubcategory ≌ (sheafLocus L J d).FullSubcategory := by
  letI := G
  letI := H
  exact onLoci (readMarked L J) (markedReadFullyFaithful L J) (readMarked_surjective L J)
    (markedAtlasLocus (index L J) D) (sheafLocus L J d) (markedLocus_iff L J d)

/-- Theorem 8.6 on independent local models. The recorded matrices,
including arrows over different indices, evaluate equivalently onto
the original semantic locus with all its arithmetic sheaf Laws. -/
def matrixSheafEquivalence :
    letI := G
    letI := recordedMatrixGroupoid (index L J) D
    (Σ i, RecordedCandidate D i) ≌ (sheafLocus L J d).FullSubcategory := by
  letI := G
  letI := H
  letI := recordedMatrixGroupoid (index L J) D
  exact (recordedMatrixLocusEquivalence (index L J) D).trans
    (markedSheafEquivalence L J d)

end SHIGURE.ConstrainedChanges.DiagramLaws
