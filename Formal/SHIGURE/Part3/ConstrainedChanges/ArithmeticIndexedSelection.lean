import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelection

/-! # Selecting vertex Laws over the translation groupoid of Definition 8.5

## Implementation notes

Selecting names precedes restriction of the declaration context in Theorem 8.6.
We restrict the native graph along the object map that packs the retained Laws.
Separate functors on fixed translations would omit comparisons between distinct
indices. The native graph also records the squares and all four marked families.
-/

universe u w z
noncomputable section
namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

namespace PolynomialIndexedNativeComparisons

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} {T : TheoryIndex (I := I) Q}
  {O : I → Type w} {A : I → Type z}
  (N : NativeData (R := R) T O) (f : ∀ i, A i → O i)

/-- The object map alone induces the comparison functor for the restricted
native graph of Definition 8.5, retaining the original index arrows. -/
def NativeData.restrictFunctor :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    (Σ i, A i) ⥤ (Σ i, O i) := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  exact {
    obj := restrictObject f
    map {X Y} a := N.restrictComparison f X Y a
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- Every comparison between images in the original native graph lifts
uniquely by the inverse of the comparison equivalence. -/
def NativeData.restrictFunctorFullyFaithful :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    (N.restrictFunctor f).FullyFaithful := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  exact {
    preimage {X Y} a := (N.restrictComparison f X Y).symm a
    map_preimage _ := rfl
    preimage_map _ := rfl }

end PolynomialIndexedNativeComparisons

namespace DiagramLaws

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (S : ∀ i v, Set ((L i).Name v))

/-- For the selection step of Theorem 8.6, every retained equation is
already satisfied on all test algebras by the original diagram. -/
def selectObject (i : I) (D : SemanticDiagram (L i).compile R) :
    SemanticDiagram ((L i).select (S i)).compile R :=
  ((L i).select (S i)).pack ((L i).forget D) (fun v n => (L i).forget_holds D v n.val)

/-- Select Law names independently at every translation and vertex while
keeping all simultaneous comparisons of Definition 8.5. -/
def indexedSelectFunctor :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (S i)).compile) Q same
      (index (fun i => (L i).select (S i)) T)
    IndexedSemanticDiagram (fun i => (L i).compile) (R := R) ⥤
      IndexedSemanticDiagram (fun i => ((L i).select (S i)).compile) (R := R) :=
  ((index (fun i => (L i).select (S i)) T).nativeData (R := R)).restrictFunctor
    (selectObject (R := R) L S)

end DiagramLaws
end SHIGURE.ConstrainedChanges
