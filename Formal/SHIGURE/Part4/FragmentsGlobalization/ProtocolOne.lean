import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRepresentatives

/-! # The degree-one class map for a two-term complex in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Milnor
namespace Pair
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Every possible right hand side is a cocycle. -/
def row : B →+ Closed (complex f) 1 where
  toFun b := ⟨(target f).symm b,by
    haveI : Subsingleton ((complex f).X (1+1)) := upper f
    exact Subsingleton.elim _ _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- Send a right hand side to its actual degree-one cohomology class. -/
def obstruction : B →+ (complex f).homology 1 :=
  (Milnor.project _ _).toAddMonoidHom.comp (row f)

/-- Every class is represented by some right hand side. -/
theorem onto : Function.Surjective (obstruction f) := by
  intro x
  obtain ⟨z,rfl⟩ := project_onto (complex f) 1 x
  refine ⟨target f z.val,congrArg (Milnor.project (complex f) 1) ?_⟩
  exact Subtype.ext ((target f).symm_apply_apply _)

/-- Vanishing detects the image of the original operation. -/
theorem zero_iff (b : B) : obstruction f b = 0 ↔ ∃ x, f x = b := by
  change Milnor.project _ _ (row f b) = 0 ↔ _
  rw [project_zero _ _ 0 (by decide)]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨source f x, (differential f x).symm.trans
      ((congrArg (target f) h).trans ((target f).apply_symm_apply b))⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(source f).symm x,(target f).injective ?_⟩
    rw [differential,AddEquiv.apply_symm_apply]
    exact ((target f).apply_symm_apply _).symm

/-- Each finite surjective system has zero first cohomology. -/
theorem trivial_one (h : Function.Surjective f) : Subsingleton ((complex f).homology 1) := by
  have vanish (x : (complex f).homology 1) : x = 0 := by
    obtain ⟨b,rfl⟩ := onto f x
    exact (zero_iff f b).mpr (h b)
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩

end Pair

end SHIGURE.Protocol
