import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData
import Formal.SHIGURE.Part4.DeformationsObstructions.BandOnPair

/-! # A cover with a proper inclusion in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test.Nested
open SHIGURE.Banded.Test

/-- A full patch with a proper nonempty subpatch. -/
def cover (i : Fin 2) : Set Bool := if i = 0 then Set.univ else {true}

/-- The zeroth patch contains every intersection. -/
theorem top (A : Region cover) : A ≤ piece cover 0 := Set.subset_univ _

/-- Integer displacements on a larger patch disappear on a smaller one. -/
def data : Diagram.{0,0,0,0,0} cover := by
  classical
  exact {
    G := Unit
    Obj := fun _ => Unit
    cat := fun _ => integers
    obj := fun _ => ()
    cut := fun {A B} _ {_ _} f => if B ≤ A then f else (0 : ℤ)
    cut_id := by intros; split <;> rfl
    cut_comp := by
      intro A B h i j k f g
      split
      · rfl
      · exact (zero_add (0 : ℤ)).symm
    cut_self := by intros; simp
    cut_cut := by
      intro A B C h k i j f
      by_cases e : C ≤ A
      · rw [if_pos (e.trans h),if_pos (k.trans e),if_pos e]
      · rw [if_neg e]
        split_ifs with p q
        · exact (e (q.trans p)).elim
        all_goals rfl }

/-- Use the actual restriction from the full patch. -/
def based (g : Transitions data) : Identification data () := fun i =>
  g.entry le_rfl (top (piece cover i))

/-- The value along any common domain. -/
theorem read (g : Transitions data) {A : Region cover} {i : Fin 2} (hi : A ≤ piece cover i) :
    (based g).read hi = g.entry hi (top A) :=
  g.cut_entry hi le_rfl (top _)

/-- Every coherent system is induced from a global object. -/
theorem effective : Effective data := by
  intro g hg
  refine ⟨(),based g,?_⟩
  funext s
  rw [Identification.induced_apply,read,read,← g.entry_pair s,← g.entry_swap]
  exact hg.entry_comp _ _ _

end Test.Nested

end SHIGURE.Banded.Loop
