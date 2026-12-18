import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCofinal
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserve

/-! # Cofinal restriction to a countable tower in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
variable {c : DeclarationCover U} [Preorder c.Index]
  (h : Filtered c) {a : ℕ → c.Index} (ha : Monotone a) (hs : ∀ i, ∃ n, i ≤ a n)

/-- Each original declaration remains in some member of the sequence.
The lift of the natural numbers only aligns the universe of the index. -/
def stages : DeclarationCover U where
  Index := ULift.{u} ℕ
  piece n := c.piece (a n.down)
  subset n := c.subset (a n.down)
  covers := by
    intro d b
    obtain ⟨i,hi⟩ := c.covers b
    obtain ⟨n,hn⟩ := hs i
    exact ⟨⟨n⟩,h.mono hn hi⟩

/-- The ordinary order on the natural numbers. -/
def stageOrder : Preorder (stages h hs).Index :=
  Preorder.lift (ULift.down : ULift.{u} ℕ → ℕ)

attribute [local instance] stageOrder

include ha in
/-- The tower has the same kind of ordered inclusions. -/
theorem tower : Filtered (stages h hs) where
  inhabited := ⟨⟨0⟩⟩
  mono := fun ⟨i⟩ ⟨j⟩ p => h.mono (ha (show i ≤ j from p))
  later := by
    rintro ⟨i⟩ ⟨j⟩
    exact ⟨⟨max i j⟩,le_max_left i j,le_max_right i j⟩

/-- Arbitrary supports visible in the original family remain visible. -/
theorem tower_visible (R : Rules.{u,v} P) (e : R.visible c) :
    R.visible (stages h hs) := by
  intro i b
  obtain ⟨j,hj⟩ := e i b
  obtain ⟨n,p⟩ := hs j
  exact ⟨⟨n⟩,le_trans hj (h.mono p)⟩

end SHIGURE.Fragments
