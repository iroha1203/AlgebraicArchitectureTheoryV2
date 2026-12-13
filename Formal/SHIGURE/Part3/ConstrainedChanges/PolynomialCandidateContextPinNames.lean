import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedSheafColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateContextPinsAtShape

/-! # Named pins under indexed sheaf restriction in Theorem 8.6

## Implementation notes

Read the four kinds of retained names in their original summands.
Preserving each declared rank gives a natural transformation at every
arity, including zero. This leaves the action on actual sheaf maps
to the column inclusion of Construction 7.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins

variable (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "Kctx" => indexedContextOriginalDiagramIndex P S same J U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport A
local notation "bigRead" => readIndependentLawfulObjects (P := P) T
local notation "smallRead" => readIndependentLawfulObjects (P := Qctx) T
local notation "bigPins" => independentNamedPins J bigRead
local notation "smallPins" => independentNamedPins Kctx smallRead

/-- Name map for Theorem 8.6. Support from Construction 7.5 and rank preservation embed the four
classes of marks at each arity compatibly with translation arrows. -/
def contextPinNames (n : ℕ) (v : S.Vertex) :
    (smallPins).names n v ⟶ (bigPins).names n v where
  app i := by
    have keepRank (s : (theoryAtShape (Qctx i) S (same i) v).obj.signature.SortType)
        (t : (theoryAtShape (P i) S (same i) v).obj.signature.SortType)
        (ht : contextSortForget (P i) (U i) (trees i) (closed i) (fixedSorts i)
          (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v s = t)
        (hs : rankAtShape (Qctx i) S (same i) v s = n) :
        rankAtShape (P i) S (same i) v t = n :=
      ((congrArg (rankAtShape (P i) S (same i) v) ht).symm.trans
        (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i)
          (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v) s).symm).trans hs
    refine Sum.map (fun p => ⟨?_, ?_⟩) (Sum.map (fun p => ⟨?_, ?_⟩)
      (Sum.map (fun p => ⟨?_, ?_⟩) (fun p => ⟨?_, p.property⟩)))
    · exact ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v) p.val).val
    · exact keepRank _ _ (contextSharedSourceSortAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v p.val) p.property
    · exact ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v) p.val).val
    · exact keepRank _ _ (contextSharedTargetSortAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v p.val) p.property
    · exact ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v) p.val)
    · exact keepRank _ _ (contextFixedSortAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v p.val) p.property
    · exact ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v) p.val).val
  naturality {i j} φ := by
    funext p
    rcases p with p | p | p | p
    · exact congrArg Sum.inl
        (Subtype.ext (indexedContextSharedSourceNameMap P S same J U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport A φ v p.val))
    · exact congrArg (fun p => Sum.inr (Sum.inl p))
        (Subtype.ext (indexedContextSharedTargetNameMap P S same J U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport A φ v p.val))
    · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p)))
        (Subtype.ext (indexedContextFixedNameMap P S same J U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport φ v p.val))
    · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inr p)))
        (Subtype.ext (indexedContextParameterNameMap P S same J U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport A φ v p.val))

variable (D E : Σ i, IndependentLawfulObjects (P := P) T i)
local notation "ιcol" => indexedSheafColumns (same := same) U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "ιname" => contextPinNames (T := T) U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport J A

/-- Source component for Definition 8.5. The rank equality in the name identifies the arity of the
free module carrying the shared source frame. -/
private theorem sharedSourcePin_atArity (n : ℕ) (v : S.Vertex)
    (p : (namesAtArity (J.sharedSource.toRankedLabels J.rank_map v) n).obj D.1) :
    HEq ((bigPins).pin D n v (.inl p))
      (independentSharedSourcePin (same D.1) D.2.val D.2.property v p.val) := by
  rcases p with ⟨p, arity⟩
  subst n
  rfl

/-- Target component for Definition 8.5. The name's arity witness recovers the shared frame at the
translated sort for the target comparison. -/
private theorem sharedTargetPin_atArity (n : ℕ) (v : S.Vertex)
    (p : (namesAtArity (J.sharedTarget.toRankedLabels J.rank_map v) n).obj D.1) :
    HEq ((bigPins).pin D n v (.inr (.inl p)))
      (independentSharedTargetPin (same D.1) D.2.val D.2.property v p.val) := by
  rcases p with ⟨p, arity⟩
  subst n
  rfl

/-- Fixed component for Definition 8.5. Eliminating the name's rank equality exposes the original
fixed identification in the indexed family of marks. -/
private theorem fixedPin_atArity (n : ℕ) (v : S.Vertex)
    (p : (namesAtArity (J.fixed.toRankedLabels J.rank_map v) n).obj D.1) :
    HEq ((bigPins).pin D n v (.inr (.inr (.inl p))))
      (independentFixedPin (same D.1) D.2.val D.2.property v p.val) := by
  rcases p with ⟨p, arity⟩
  subst n
  rfl

/-- Mark compatibility for Theorem 8.6. The four supported name cases show that including a selected
column and including its name give the same original mark. -/
theorem indexedSheafColumns_pin (n : ℕ) (v : S.Vertex) (p : ((smallPins).names n v).obj D.1) :
    ιcol D.2 v (Marked.freeModuleSheaf T.left n) ((smallPins).pin ⟨D.1, (smLaw) D.1 D.2⟩ n v p) =
      (bigPins).pin D n v ((ιname n v).app D.1 p) := by
  rcases p with p | p | p | p
  · rcases p with ⟨p, arity⟩
    subst n
    refine eq_of_heq ((columnsAtShape_sharedSourcePin (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) D.2.val D.2.property S (same D.1) v p).trans ?_)
    symm
    exact sharedSourcePin_atArity J D _ v _
  · rcases p with ⟨p, arity⟩
    subst n
    refine eq_of_heq ((columnsAtShape_sharedTargetPin (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) D.2.val D.2.property S (same D.1) v p).trans ?_)
    symm
    exact sharedTargetPin_atArity J D _ v _
  · rcases p with ⟨p, arity⟩
    subst n
    refine eq_of_heq ((columnsAtShape_fixedPin (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) D.2.val D.2.property S (same D.1) v p).trans ?_)
    symm
    exact fixedPin_atArity J D _ v _
  · rcases p with ⟨p, arity⟩
    subst n
    exact columnsAtShape_parameterPin (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
      (unitSupport D.1) D.2.val D.2.property S (same D.1) v p

local notation "bigRows" => ofIndependentDiagrams (alignment := same) bigRead
local notation "smallRows" => ofIndependentDiagrams (D := Qctx) (alignment := same) smallRead

/-- Theorem 8.6, step 5. An original comparison of Definition 8.5 preserving
the named marks still preserves all marks after the supported restriction
of Construction 7.5, by the common index action and the column squares. -/
theorem context_preservesNamedPins
    (f : Comparison bigRows J.theory D E)
    (g : Comparison smallRows (Kctx).theory ⟨D.1, (smLaw) D.1 D.2⟩ ⟨E.1, (smLaw) E.1 E.2⟩)
    (hi : g.index = f.index)
    (comm : ∀ (v : S.Vertex) (M : T.left.Modules) x,
      ιcol E.2 v M (map M (g.whole.hom.app ((Quotient.functor S.NamedRelation).obj v)) x) =
        map M (f.whole.hom.app ((Quotient.functor S.NamedRelation).obj v)) (ιcol D.2 v M x))
    (hf : PreservesNamedPins bigRows J.theory bigPins f) :
    PreservesNamedPins smallRows (Kctx).theory smallPins g := by
  intro n v p
  let M := Marked.freeModuleSheaf T.left n
  let a := (Quotient.functor S.NamedRelation).obj v
  apply indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport E.2 v M
  refine (comm v M ((smallPins).pin ⟨D.1, (smLaw) D.1 D.2⟩ n v p)).trans ?_
  refine (congrArg (map M (f.whole.hom.app a))
    (indexedSheafColumns_pin U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport J A D n v p)).trans ?_
  refine (hf n v ((ιname n v).app D.1 p)).trans ?_
  refine Eq.trans ?_ (indexedSheafColumns_pin U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A E n v (((smallPins).names n v).map g.index p)).symm
  apply congrArg ((bigPins).pin E n v)
  rw [hi]
  exact (congrFun ((ιname n v).naturality f.index) p).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
