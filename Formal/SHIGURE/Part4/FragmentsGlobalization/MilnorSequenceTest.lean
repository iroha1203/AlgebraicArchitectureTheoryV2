import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorVanishing
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSequence
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumnTest

/-! # The actual projections for the constant integer tower in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- A constant family has just its initial value as free data. -/
theorem constant_recovers (i : ℤ) :
    Exhaustion.Recovers (integers.X i) (fun n => (levels n).X i)
      (fun n => (stay n).f i) (fun _ => id) := by
  intro x h
  refine ⟨x 0,?_,fun y hy => hy 0⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (h n)

/-- Theorem 13.5 specializes to the identity tower with its original
degree groups, without computing the cohomology object by reduction. -/
theorem constant_exact (i : ℤ) :
    (milnor levels stay (C := integers) (fun _ => 𝟙 integers)
      (fun _ => Category.id_comp _) (fun _ _ x => ⟨x,rfl⟩) constant_recovers i).ShortExact :=
  milnor_exact _ _ _ _ _ _ i

/-- The additional obstruction vanishes here by the actual induced transitions. -/
theorem constant_vanishes (i : ℤ) :
    Subsingleton (cohomology levels stay (i-1)).L1 := by
  apply vanishes
  apply mittagLeffler_of_surjective
  intro n x
  refine ⟨x,?_⟩
  change homologyMap (𝟙 integers) (i-1) x = x
  rw [homologyMap_id]
  rfl

end Test

end SHIGURE.Milnor
