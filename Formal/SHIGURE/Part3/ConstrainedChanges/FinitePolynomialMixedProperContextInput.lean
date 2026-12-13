import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # A proper supported context of the original two-index mixed fixture -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedProperContextInput

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  PolynomialIndexedMixedContextInputExample

/-- Choose two translation indices as allowed by Definition 8.5 and transport the retained source
sort between them. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Use the category underlying the chosen groupoid of Definition 8.5 to compose index arrows when
checking support. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory
/-- Use the path category of the given shape quiver to check closure of the representatives retained
in Theorem 8.6. -/
local instance : Category.{0} (Paths shape.Vertex) :=
  @Paths.categoryPaths shape.Vertex shape.quiver

local notation "same" => fun _ : Bool => (rfl : shape = shape)
local notation "sourceTheory" => originalIndex.theory.toTheoryIndex.theory false

/-- The unique index arrow from the first record to the given record. -/
private def fromFirst : (i : Bool) → (false : Bool) ⟶ i
  | false => 𝟙 false
  | true => originalIndexArrow

/-- Retain the image of the original first source sort under the original
source theory gauge at each index. -/
def retainedSourceSort (i : Bool) : Bool :=
  Theory.sortMap ((sourceTheory).map (fromFirst i)).hom false

/-- The original index action sends each retained source sort to the retained sort at its target. -/
private theorem retainedSourceSort_map {i j : Bool} (φ : i ⟶ j) :
    Theory.sortMap ((sourceTheory).map φ).hom (retainedSourceSort i) = retainedSourceSort j := by
  have sameArrow : fromFirst i ≫ φ = fromFirst j :=
    InducedCategory.hom_ext (Subsingleton.elim _ _)
  have sameMap := ((sourceTheory).map_comp (fromFirst i) φ).symm.trans
    (congrArg (fun f : (false : Bool) ⟶ j => (sourceTheory).map f) sameArrow)
  have sameHom := congrArg (fun f : (sourceTheory).obj false ⟶ (sourceTheory).obj j => f.hom) sameMap
  exact (congrFun (Theory.sortMap_comp ((sourceTheory).map (fromFirst i)).hom
    ((sourceTheory).map φ).hom).symm false).trans
    (congrArg (fun f => Theory.sortMap f false) sameHom)

/-- Only one sort is retained at each original source. The whole target
context retains the image of the original generator at both indices. -/
def mixedProperU (i : Bool) (v : (spec i).shape.Vertex) :
    DeclarationContext (diagramPresentation (spec i) v) :=
  match v with
  | false => {
    declarations := {Declaration.sort (retainedSourceSort i)}
    closed kept := by
      have h := Set.mem_singleton_iff.mp kept
      subst h
      rw [Declaration.sort_dependencies]
      exact Set.empty_subset _ }
  | true => fullU i true

/-- The opposite source sort of each original diagram is omitted. -/
theorem mixedProperU_omits_source_sort (i : Bool) :
    Declaration.sort (Bool.not (retainedSourceSort i)) ∉ (mixedProperU i false).declarations := by
  intro kept
  have equal := Set.mem_singleton_iff.mp kept
  have sorts : Bool.not (retainedSourceSort i) = retainedSourceSort i := Declaration.sort.inj equal
  cases h : retainedSourceSort i <;> simp [h] at sorts

/-- The full target context keeps every declaration after identifying the target vertex. -/
private theorem mixedProperU_mem_full_target {i b : Bool} (target : b = true)
    (d : Declaration (diagramPresentation (spec i) b)) :
    d ∈ (mixedProperU i b).declarations := by
  cases target
  exact Set.mem_univ _

/-- For the original sorts-only signature, closure of the sorts supplies support for the representative. -/
private theorem representativeSupported_of_sorts {i j a b : Bool}
    (J : Interpretation (diagramPresentation (spec i) a).theory
      (diagramPresentation (spec j) b).theory)
    (sorts : ∀ s, Declaration.sort s ∈ (mixedProperU i a).declarations →
      Declaration.sort (J.onSort s) ∈ (mixedProperU j b).declarations) :
    RepresentativeSupported J (mixedProperU i a) (mixedProperU j b) where
  sorts := sorts
  operations op := by
    cases op with
    | total t => change Empty at t; exact nomatch t
    | quantity q => change Empty at q; exact nomatch q
    | partialOp p => change Empty at p; exact nomatch p
  relations r := by change Empty at r; exact nomatch r
  domains p := by change Empty at p; exact nomatch p
  total t := by change Empty at t; exact nomatch t
  quantity q := by change Empty at q; exact nomatch q
  partialDefined p := by change Empty at p; exact nomatch p
  definedPartial p := by change Empty at p; exact nomatch p
  preserves l := by
    have empty : Empty := l.val
    exact nomatch empty

/-- The sorts-only representative comparison requires no operation, quantity, or law witnesses. -/
private theorem emptyComparisonSupported {i j a b : Bool}
    {J L : Interpretation (diagramPresentation (spec i) a).theory
      (diagramPresentation (spec j) b).theory}
    (w : ComparisonWitness J L) :
    ComparisonSupported w (mixedProperU i a) (mixedProperU j b) where
  operation op := by
    cases op with
    | total t => change Empty at t; exact nomatch t
    | quantity q => change Empty at q; exact nomatch q
    | partialOp p => change Empty at p; exact nomatch p
  relation r := by change Empty at r; exact nomatch r
  partialDomain p := by change Empty at p; exact nomatch p

/-- On source sorts, the representative of an index arrow is its original index action. -/
private theorem indexRepresentative_source_sort {i j : Bool} (φ : i ⟶ j) (s : Bool) :
    (representatives.representative
      (⟨φ, (𝟙 (show Paths shape.Vertex from false))⟩ :
        (⟨i,false⟩ : Bool × Paths shape.Vertex) ⟶ ⟨j,false⟩)).onSort s =
      Theory.sortMap ((sourceTheory).map φ).hom s :=
  congrArg (fun f : (sourceTheory).obj i ⟶ (sourceTheory).obj j => Theory.sortMap f.hom s)
    (index_base φ false)

/-- The same proper selections support every original indexed representative. -/
private theorem mixedProperRepresentativesClosed :
    representatives.chosen.Closed (indexedPathContexts spec shape same mixedProperU) where
  representative {x y} h := by
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,b⟩
    rcases h with ⟨φ,p⟩
    apply representativeSupported_of_sorts (i := i) (j := j) (a := a) (b := b)
    intro s kept
    cases p with
    | nil =>
      cases a
      · have sameSort : s = retainedSourceSort i := Declaration.sort.inj
          (Set.mem_singleton_iff.mp kept)
        subst s
        exact Set.mem_singleton_iff.mpr (congrArg Declaration.sort
          ((indexRepresentative_source_sort φ (retainedSourceSort i)).trans
            (retainedSourceSort_map φ)))
      · exact Set.mem_univ _
    | cons p e => exact mixedProperU_mem_full_target e.property.2 _
  unit x := emptyComparisonSupported (i := x.1) (j := x.1) (a := x.2) (b := x.2) _
  composition {x _ y} _ _ :=
    emptyComparisonSupported (i := x.1) (j := y.1) (a := x.2) (b := y.2) _
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- The proper source contexts support the very same authored within-index
path representatives and unit and composition trees. -/
theorem mixedProperPathsClosed (i : Bool) :
    (diagramPathChoices (spec i) (fiberPathTrees i)).Closed
      (fun v => mixedProperU i (show (spec i).shape.Vertex from v)) where
  representative {a b} p := by
    apply representativeSupported_of_sorts (i := i) (j := i) (a := a) (b := b)
    intro s kept
    cases p with
    | nil => exact kept
    | cons p e => exact mixedProperU_mem_full_target e.property.2 _
  unit a := emptyComparisonSupported (i := i) (j := i) (a := a) (b := a) _
  composition {a _ b} _ _ := emptyComparisonSupported (i := i) (j := i) (a := a) (b := b) _
  identificationLeft r := nomatch r
  identificationRight r := nomatch r
  identification r := nomatch r

/-- Restrict the original mixed input, keeping its actual representative
choices and proofs of the original index and generator equations. -/
def mixedProperContextInput : IndexedContextInput spec shape same originalIndex mixedProperU where
  representatives := representatives
  supported := mixedProperRepresentativesClosed
  index_base := index_base
  edge_tree := edge_tree
  sharedSource_names _ _ p _ := False.elim p.2.property
  sharedTarget_names _ _ p _ := False.elim p.2.property
  parameter_names _ _ p _ := nomatch (show Empty from p.val)

/-- The fixture has no shared fixed sorts requiring an additional context support proof. -/
theorem mixedProperFixedSorts (i : Bool) :
    ∀ f s, Declaration.sort (((spec i).fixedNames f).val.onSort s) ∈
      (mixedProperU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- All fixed total operation names in the fixture are retained. -/
theorem mixedProperFixedTotals (i : Bool) :
    ∀ f t, Declaration.total (((spec i).fixedNames f).val.onTotal t) ∈
      (mixedProperU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- All fixed quantity names in the fixture are retained. -/
theorem mixedProperFixedQuantities (i : Bool) :
    ∀ f q, Declaration.quantity (((spec i).fixedNames f).val.onQuantity q) ∈
      (mixedProperU i ((spec i).fixedVertex f)).declarations := by
  intro f
  change Empty at f
  exact nomatch f

/-- The proper context supports all additional polynomial equations of this fixture. -/
theorem mixedProperExtraSupport (i : Bool) :
    ∀ e, (↑((spec i).extraEquation e).vars : Set (spec i).Coordinate) ⊆
      retainedDiagramCoordinates (spec i) (mixedProperU i) := by
  intro e
  change Empty at e
  exact nomatch e

/-- The proper context supports all unit conditions of this fixture. -/
theorem mixedProperUnitSupport (i : Bool) :
    ∀ e, (↑((spec i).unitValue e).vars : Set (spec i).Coordinate) ⊆
      retainedDiagramCoordinates (spec i) (mixedProperU i) := by
  intro e
  change Empty at e
  exact nomatch e

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedProperContextInput
