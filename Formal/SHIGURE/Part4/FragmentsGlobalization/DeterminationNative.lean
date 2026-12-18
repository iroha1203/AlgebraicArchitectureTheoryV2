import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationSections
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRealize

/-! # Finite determination of the entire primitive interpretation

Proposition 13.9 uses the countable cofinal tower from Theorem
13.2. The reading maps transport reconstructed sections to diagrams.

## Implementation notes

Use the cofinal sequence and the strict native diagrams of
Theorem 13.2. Keeping the full local diagram rather than just a
set of objects ensures that arrows are recovered as well.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CategoryTheory Opposite DeclarationContext StrictMatching Fragments Solutions
namespace Stable
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  (hc : Filtered c) {a : ℕ → c.Index} (ha : Monotone a) (hs : ∀ i, ∃ n, i ≤ a n)
  (F : ℕᵒᵖ ⥤ Type v) (N : ℕ) (h : ∀ n ≥ N, Function.Bijective (step F n))
attribute [local instance] stageOrder

/-- Forget only the universe lift used in Theorem 13.2. -/
def down : (stages hc hs).Index →o ℕ where
  toFun n := ULift.down n
  monotone' := fun _ _ p => p

/-- The solution tower on the lifted indexing order. -/
abbrev towerSets := (down hc hs).monotone.functor.op ⋙ F

/-- Reindex a section without changing any solution. -/
def reindex (x : F.sections) : (towerSets hc hs F).sections where
  val i := x.val (op (down hc hs i.unop))
  property f := x.property ((down hc hs).monotone.functor.op.map f)

variable {L : Cat.{u,u+1}} (d : Readings (tower hc ha hs) (towerSets hc hs F) L)

/-- From a single stage solution recover all objects and arrows over U. -/
def realize (x : F.obj (op N)) : L ⥤ Native U :=
  d.global (reindex hc hs F (lift F N h x))

/-- The interpretation on each actual piece is that of the recovered solution. -/
theorem realize_at (x : F.obj (op N)) (n : ℕ) :
    realize hc ha hs F N h d x ⋙ Selected.modelRestriction (c.subset (a n)) =
      d.read ⟨n⟩ (fill F N h x n) :=
  d.global_at (reindex hc hs F (lift F N h x)) ⟨n⟩

/-- In particular, the recovered diagram restricts to the prescribed one. -/
theorem realize_self (x : F.obj (op N)) :
    realize hc ha hs F N h d x ⋙ Selected.modelRestriction (c.subset (a N)) =
      d.read ⟨N⟩ x := by
  rw [realize_at,fill_self]

end Stable

end SHIGURE.Determination
