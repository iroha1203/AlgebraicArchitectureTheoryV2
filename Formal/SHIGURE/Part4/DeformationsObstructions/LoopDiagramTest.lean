import Formal.SHIGURE.Part4.DeformationsObstructions.LoopPermutation
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopTriangle
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData

/-! # A nonabelian intersection diagram for Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

/-- Four coinciding patches with S₃ as automorphism group, and the
same restriction on all representatives. -/
def permutations : Diagram.{0,0,0,0,0} repeated where
  G := Unit
  Obj _ := SingleObj (Equiv.Perm (Fin 3))
  obj _ := base
  cut := fun {_ _} _ {_ _} f => f
  cut_id _ _ := rfl
  cut_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  cut_self _ := rfl
  cut_cut := fun {_ _ _} _ _ {_ _} _ => rfl

/-- The group sheaf on the first member uses the actual automorphisms. -/
def exampleSheaf : Sheaf (⊥ : GrothendieckTopology (Within (piece repeated 0))) GrpCat.{0} :=
  (system permutations (here 0 le_rfl)).automorphisms _ (Presheaf.isSheaf_bot _)

/-- The transposition as a transition on every ascending edge. -/
def swaps : Transitions permutations := fun _ => first

/-- Even a constant choice on the ascending edges can have nontrivial
loop on the triple indexed by 0,1,2. -/
theorem nontrivial (A : Region repeated) :
    around swaps (inside A 0) (inside A 1) (inside A 2) ≠ 1 := by
  rw [around,ne_eq,defect_one,Transitions.entry_of_lt _ _ _ (by decide),
    Transitions.entry_of_lt _ _ _ (by decide),Transitions.entry_of_lt _ _ _ (by decide)]
  intro h
  change first ≫ first = first at h
  have e := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
  exact (by decide : (0 : Fin 3) ≠ 1) e

end Test

end SHIGURE.Banded.Loop
