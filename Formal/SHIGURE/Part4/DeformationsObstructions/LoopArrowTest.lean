import Formal.SHIGURE.Part4.DeformationsObstructions.LoopIdentification
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCorrectionTest

/-! # Nontrivial comparisons of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

open Fixed

/-- Take the same nontrivial identification on each of the four members. -/
def moved : Identification permutations () := fun _ => first

/-- A change of identification induces a genuinely nonidentity
automorphism at each vertex. -/
theorem change_visible (i : Fin 4) :
    component (change same moved swaps) i ≠ 𝟙 _ := by
  change inv (𝟙 base) ≫ first ≠ 𝟙 base
  rw [IsIso.inv_id,Category.id_comp]
  intro h
  have q := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
  exact (by decide : (1 : Fin 3) ≠ 0) q

/-- For the identity transitions a comparison cannot move just one
end of a nonempty edge. -/
theorem endpoints (f : induced swaps same ⟶ induced swaps same) :
    component f 0 = component f 1 := by
  have h := Arrow.square f (inside (piece repeated 0) 0) (inside (piece repeated 0) 1)
  rw [edges_induced,entry_induced] at h
  change (inv (𝟙 base) ≫ 𝟙 base) ≫ component f 0 =
    component f 1 ≫ inv (𝟙 base) ≫ 𝟙 base at h
  simpa only [IsIso.inv_id,Category.id_comp,Category.comp_id] using h

end Test

end SHIGURE.Banded.Loop
