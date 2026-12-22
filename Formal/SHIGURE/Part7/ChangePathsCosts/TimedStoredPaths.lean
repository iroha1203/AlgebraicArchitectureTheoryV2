import Formal.SHIGURE.Part7.ChangePathsCosts.TimedTreeDecompositionPaths
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedTreeSchedule

/-! # Decoding timed winners after a single evaluation of each bag (Theorem E.6)

## Implementation notes

We store the orientation and compute each local minimum at its final depth.
The table of optimal assignments agrees with the original tree computation.
A multiset then stores the decoded tuples so comparisons can read their actual
states and incidence data without decoding every pair afresh. Different names
may represent the same underlying path. Using a multiset keeps these occurrences
and avoids requiring decidable equality of path records.

The value and membership theorems compare with direct enumeration using only
agreement between the local tests and the supplied test on decoded tuples.
Neither enumeration nor a prior optimizer is needed to run the tree.
-/

namespace SHIGURE.TimedPaths.Native

open CategoryTheory SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search SHIGURE.FiniteDetermination.Search.Labeling

universe u v w p ph b bh j q d r

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
    {P : Type p} [Groupoid.{ph} P] {B : Type b} [Groupoid.{bh} B]
    (S : Steps L P) (D : Restrictions S.Solution B)
    (K : Catalogue I) (M : Catalogue P) (N : Catalogue B)

variable {J : Type j} [Fintype J] [DecidableEq J] {n : ℕ}
    (pos : J → Fin (n + 1)) (fixed : J → L.Node)

variable {Q : Type q} [Fintype Q] {U : Type d} [Fintype U]
    (F : U → TreeOptimization.Term (Variables S D K M N fixed (n := n)))
    (c : Q → D.Record → ℚ≥0)
    {V : Type r} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V) (bags : V → Finset (Slot n J))
    (hr : ∀ k, (G.induce {t | k ∈ bags t}).Connected)
    (site : Alphabet.Factor n J U Q → V)
    (hs : ∀ d, ((alphabet S D K M N).terms (src S D) (tgt S D) fixed pos F c d).support ⊆
      bags (site d))

/-- Compute the winning assignments by storing the orientation and updating each
bag only when its children are complete. -/
def storedTree : Value × Finset (∀ k, Variables S D K M N fixed (n := n) k) :=
  optimizeScheduled ((alphabet S D K M N).terms (src S D) (tgt S D) fixed pos F c)
    hG root bags hr site hs

/-- The entire output, including all ties and the absence of a solution,
is independent of the evaluation schedule. -/
theorem storedTree_eq :
    storedTree S D K M N pos fixed F c hG root bags hr site hs =
      solveTree S D K M N pos fixed F c hG root bags hr site hs :=
  optimizeScheduled_eq _ hG root bags hr site hs

/-- Decode once per winning assignment and retain all names, with multiplicity. -/
def runTree : Value × Multiset (Tables S D pos fixed) :=
  let out := storedTree S D K M N pos fixed F c hG root bags hr site hs
  (out.1, out.2.val.filterMap (decode S D K M N pos fixed))

/-- Every returned tuple comes from an optimal assignment of the original tree. -/
theorem mem_runTree_iff (x : Tables S D pos fixed) :
    x ∈ (runTree S D K M N pos fixed F c hG root bags hr site hs).2 ↔
      ∃ u ∈ (solveTree S D K M N pos fixed F c hG root bags hr site hs).2,
        decode S D K M N pos fixed u = some x := by
  unfold runTree
  rw [storedTree_eq]
  exact Multiset.mem_filterMap _ _

variable (pins : Enumeration J) {H : Tables S D pos fixed → Prop}
    (s : Scan H)
    (ok : ∀ u x, decode S D K M N pos fixed u = some x →
      ((∀ d, (F d).test (onSet u (F d).support) = true) ↔ H x))

include pins s ok

/-- The computed value agrees with the direct finite search even at infinity. -/
theorem runTree_value :
    (runTree S D K M N pos fixed F c hG root bags hr site hs).1 =
      (optimize S D K M N pos fixed pins c s).1 := by
  unfold runTree
  rw [storedTree_eq]
  exact (alphabet S D K M N).local_value (src S D) (tgt S D) fixed pos F c s ok
    hG root bags hr site hs pins

/-- Every retained assignment decodes successfully. Rejected or suboptimal tuples cannot
occur even once, and a successful decode to an optimal tuple suffices. -/
theorem mem_storedTree_iff (u : ∀ k, Variables S D K M N fixed (n := n) k) :
    u ∈ (storedTree S D K M N pos fixed F c hG root bags hr site hs).2 ↔
      ∃ x, decode S D K M N pos fixed u = some x ∧ x ∈ (optimize S D K M N pos fixed pins c s).2 := by
  rw [storedTree_eq]
  exact (alphabet S D K M N).mem_local_iff (src S D) (tgt S D) fixed pos F c s ok
    hG root bags hr site hs pins u

/-- Membership in the decoded multiset coincides with membership in the full
search, without identifying different witnesses or choosing representatives. -/
theorem mem_runTree_iff_optimal (x : Tables S D pos fixed) :
    x ∈ (runTree S D K M N pos fixed F c hG root bags hr site hs).2 ↔
      x ∈ (optimize S D K M N pos fixed pins c s).2 := by
  rw [mem_runTree_iff]
  exact (alphabet S D K M N).local_objects (src S D) (tgt S D) fixed pos F c s ok
    hG root bags hr site hs pins x

end SHIGURE.TimedPaths.Native
