import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons

/-! # Restriction of native comparisons to a family of objects

## Implementation notes

The native graph includes all four point families and the underlying theory
arrows. Restriction along an arbitrary object map only reads this graph.
Consequently the same vertex isomorphisms lift in both directions, with
no test on how the objects themselves were presented.
-/

universe u w z
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory SemanticChanges.CompletionCandidates

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} {T : TheoryIndex (I := I) Q}
  {O : I → Type w} {A : I → Type z}
  (N : NativeData (R := R) T O) (f : ∀ i, A i → O i)

/-- Each label is still tested over every algebra at the original point. -/
def NativeData.restrictPins (p : StatePins T O N.model) :
    StatePins T A (fun i x => N.model i (f i x)) where
  labels := p.labels
  point i x := p.point i (f i x)

/-- Precompose only the diagram argument of the entire native graph. -/
def NativeData.restrictObjects : NativeData (R := R) T A where
  model i x := N.model i (f i x)
  edge i x := N.edge i (f i x)
  edge_base i x := N.edge_base i (f i x)
  sharedSource := N.restrictPins f N.sharedSource
  sharedTarget := N.restrictPins f N.sharedTarget
  fixed := N.restrictPins f N.fixed
  parameter := N.restrictPins f N.parameter

/-- Object map for Definition 8.5. The chosen family maps keep the translation index fixed so native
comparisons can be restricted over their original theory arrows. -/
def restrictObject (D : Σ i, A i) : Σ i, O i := ⟨D.1, f D.1 D.2⟩

/-- Native comparisons with unchanged endpoints have the same index,
vertex isomorphisms, edge squares and marked points. -/
def NativeData.restrictComparison (D E : Σ i, A i) :
    Comparison T (N.restrictObjects f) D E ≃
      Comparison T N (restrictObject f D) (restrictObject f E) where
  toFun a := ⟨a.index, a.vertexIso, a.vertex_base, a.square, a.shared_source,
    a.shared_target, a.fixed, a.parameter⟩
  invFun a := ⟨a.index, a.vertexIso, a.vertex_base, a.square, a.shared_source,
    a.shared_target, a.fixed, a.parameter⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (B : (Σ i, O i) → Prop) (p : ∀ D, B (restrictObject f D))

/-- The full subgroupoid selected by the given object test. -/
def NativeData.selected :
    letI := groupoid T N
    ObjectProperty (Σ i, O i) := by
  letI := groupoid T N
  exact B

/-- Restricting objects gives an actual functor into the corresponding full
subcategory. Neither composition nor identity changes the marked vectors. -/
def NativeData.readObjects (p : ∀ D, B (restrictObject f D)) :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    (Σ i, A i) ⥤ (N.selected B).FullSubcategory := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  exact {
    obj D := ⟨restrictObject f D, p D⟩
    map {X Y} a := ObjectProperty.homMk (N.restrictComparison f X Y a)
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- The same native comparison lifts uniquely, even if the object map
forgets additional data. -/
def NativeData.readObjectsFullyFaithful :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    (N.readObjects f B p).FullyFaithful := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  exact {
    preimage {X Y} a := (N.restrictComparison f X Y).symm a.hom
    map_preimage _ := rfl
    preimage_map _ := rfl }

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons
