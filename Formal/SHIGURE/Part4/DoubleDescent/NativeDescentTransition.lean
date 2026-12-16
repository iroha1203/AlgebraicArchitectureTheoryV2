import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentComponent

/-!
# Identifications of a shared sort in Theorem 10.3

Use the least context containing the sort to compare any two appearances
of its carrier. The restriction axiom identifies this map with the
component of the given isomorphism on any larger overlap.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)
  (s : P.signature.SortType)

/-- The least context retaining a single sort. -/
abbrev sortContext (P : PrimitivePresentation.{u}) (s : P.signature.SortType) :
    DeclarationContext P := closure {Declaration.sort s}

/-- The generating declaration is retained. -/
theorem retained : Declaration.sort s ∈ (sortContext P s).declarations :=
  subset_closure _ (Set.mem_singleton _)

/-- Every patch containing a sort includes the least context of that sort. -/
theorem inside {V : DeclarationContext P} (h : Declaration.sort s ∈ V.declarations) :
    sortContext P s ≤ V :=
  closure_le_iff.mpr (Set.singleton_subset_iff.mpr h)

/-- The original local model, with no change of its carrier. -/
abbrev pieceModel (i : cover.Index) : Models (cover.piece i) := A.obj i

variable {i j l : cover.Index}
  (hi : Declaration.sort s ∈ (cover.piece i).declarations)
  (hj : Declaration.sort s ∈ (cover.piece j).declarations)
  (hl : Declaration.sort s ∈ (cover.piece l).declarations)

/-- The transition from carrier j to carrier i at a shared sort. -/
def transition :
    (pieceModel cover A j).obj.carrier s → (pieceModel cover A i).obj.carrier s :=
  component (A := pieceModel cover A j) (B := pieceModel cover A i)
    (a := inside s hj) (b := inside s hi) (A.iso i j (inside s hi) (inside s hj)).hom
    s (retained s)

/-- The calculated transition is the component of the original overlap
isomorphism on every common subcontext retaining this sort. -/
theorem transition_eq {W : DeclarationContext P} (a : W ≤ cover.piece i) (b : W ≤ cover.piece j)
    (h : Declaration.sort s ∈ W.declarations) (x : (pieceModel cover A j).obj.carrier s) :
    transition cover A s (a h) (b h) x =
      component (A := pieceModel cover A j) (B := pieceModel cover A i)
        (a := b) (b := a) (A.iso i j a b).hom s h x := by
  have e := component_pull (A := pieceModel cover A j) (B := pieceModel cover A i)
    (a := b) (b := a) (A.iso i j a b).hom s (inside s h) (retained s) x
  rw [A.restrict] at e
  exact e

/-- The self-transition is the identity on the original local carrier. -/
theorem transition_self (x : (pieceModel cover A i).obj.carrier s) :
    transition cover A s hi hi x = x := by
  unfold transition
  rw [A.unit]
  exact component_id _ _ _

/-- The cocycle of Theorem 10.3 holds without any casts at the original carriers. -/
theorem transition_comp (x : (pieceModel cover A l).obj.carrier s) :
    transition cover A s hi hj (transition cover A s hj hl x) = transition cover A s hi hl x := by
  have e := component_comp (A := pieceModel cover A l) (B := pieceModel cover A j)
    (D := pieceModel cover A i) (a := inside s hl) (b := inside s hj) (d := inside s hi)
    (A.iso j l (inside s hj) (inside s hl)).hom s (retained s)
    (A.iso i j (inside s hi) (inside s hj)).hom x
  rw [A.cocycle] at e
  exact e.symm

end SHIGURE.Inclusion.Native
