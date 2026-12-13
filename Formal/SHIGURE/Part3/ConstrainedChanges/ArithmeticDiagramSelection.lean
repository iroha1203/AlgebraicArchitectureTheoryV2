import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramComparisons

/-! # Restricting the vertex Laws of Definition 8.5

## Implementation notes

Keep the original diagram presentation fixed and select names before forming
the finite coefficient equations. Different names can contribute the same
generator, so selecting generators would lose the original indexing.
Forgetting to the original model and packing it again gives a functor between
the two compiled diagrams with their native simultaneous comparisons.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)

/-- Restrict the finite list of Definition 6.1 equations independently at each
vertex. The original signature and each retained pair of terms stay fixed. -/
def select (S : ∀ v, Set (L.Name v)) : DiagramLaws P where
  Name v := ↥(S v)
  finite _ := by infer_instance
  law v i := L.law v i.val

/-- The semantic test for `select` uses the original terms on all test algebras
at exactly the names retained in the Definition 8.5 presentation. -/
theorem select_holds_iff (S : ∀ v, Set (L.Name v)) (D : SemanticDiagram P R) :
    (L.select S).Holds D ↔
      ∀ v i, i ∈ S v → (D.models v).val.satisfiesLaw (algebraMap k R) (L.law v i).2.2 :=
  ⟨fun h v i hi => h v ⟨i, hi⟩, fun h v i => h v i.val i.property⟩

/-- Selecting every name recovers the independent test of the original family. -/
theorem select_univ_holds_iff (D : SemanticDiagram P R) :
    (L.select (fun _ => Set.univ)).Holds D ↔ L.Holds D :=
  ⟨fun h v i => h v ⟨i, Set.mem_univ i⟩, fun h v i => h v i.val⟩

variable {S T U : ∀ v, Set (L.Name v)}

/-- On independent models, inclusion alone lets us forget extra vertex Laws. -/
theorem select_holds_of_subset (h : ∀ v, S v ⊆ T v) {D : SemanticDiagram P R}
    (hD : (L.select T).Holds D) : (L.select S).Holds D :=
  fun v i => hD v ⟨i.val, h v i.property⟩

/-- Restriction of Definition 8.5 diagrams along inclusion of Law names.
The source equations supply the proof needed to pack the target diagram. -/
def selectFunctor (h : ∀ v, S v ⊆ T v) :
    SemanticDiagram (L.select T).compile R ⥤ SemanticDiagram (L.select S).compile R where
  obj D := (L.select S).pack ((L.select T).forget D)
    (L.select_holds_of_subset h ((L.select T).forget_holds D))
  map a := ⟨a.vertexIso, a.shared_source, a.shared_target, a.fixed, a.square, a.parameter⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original diagram underlying `selectFunctor` retains every edge,
fixed identification and parameter together with all vertex models. -/
theorem selectFunctor_forget (h : ∀ v, S v ⊆ T v) (D : SemanticDiagram (L.select T).compile R) :
    (L.select S).forget ((L.selectFunctor h).obj D) = (L.select T).forget D := rfl

/-- `selectFunctor` retains both directions of the native linear isomorphism
at each vertex even when all Law names there are dropped. -/
theorem selectFunctor_map_vertexIso (h : ∀ v, S v ⊆ T v)
    {D E : SemanticDiagram (L.select T).compile R} (a : D ⟶ E) (v : P.shape.Vertex) :
    ((L.selectFunctor h).map a).vertexIso v = a.vertexIso v := rfl

/-- The matrix readout of `selectFunctor` agrees with the original GL family. -/
theorem selectFunctor_map_matrices (h : ∀ v, S v ⊆ T v)
    {D E : SemanticDiagram (L.select T).compile R} (a : D ⟶ E) :
    ((L.selectFunctor h).map a).matrices = a.matrices := rfl

/-- Every simultaneous comparison between restricted objects lifts uniquely
since Definition 8.5 imposes the extra Laws on objects alone. -/
def selectFunctorFullyFaithful (h : ∀ v, S v ⊆ T v) :
    (L.selectFunctor (R := R) h).FullyFaithful where
  preimage a := ⟨a.vertexIso, a.shared_source, a.shared_target, a.fixed, a.square, a.parameter⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Retaining the same Law names gives the identity on the compiled groupoid. -/
theorem selectFunctor_id (S : ∀ v, Set (L.Name v)) :
    L.selectFunctor (R := R) (S := S) (T := S) (fun _ => Set.Subset.rfl) =
      𝟭 (SemanticDiagram (L.select S).compile R) := rfl

/-- Nested restrictions of Definition 8.5 Law names agree on both diagrams
and simultaneous comparisons with the direct restriction. -/
theorem selectFunctor_comp (hST : ∀ v, S v ⊆ T v) (hTU : ∀ v, T v ⊆ U v) :
    L.selectFunctor (R := R) hTU ⋙ L.selectFunctor hST =
      L.selectFunctor (S := S) (T := U) (fun v => (hST v).trans (hTU v)) := rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
