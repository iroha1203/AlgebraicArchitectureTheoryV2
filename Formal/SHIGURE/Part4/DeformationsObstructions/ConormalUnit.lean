import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIsoTest

/-! # The identity cover of the test ring -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Test
open SiteCech SiteCech.Kernel Opposite

/-- The identity cover for the test of Theorem 12.13. -/
def cover : Unit → Over point.unop := fun _ => Over.mk (𝟙 _)

/-- Its products at all nonempty tuples. -/
def nerve : Nerve cover where
  obj _ := cover ()
  proj _ _ := 𝟙 _
  limit _ := mkFanLimit _ (fun s => s.proj 0)
    (by intro s i; ext; exact Subsingleton.elim _ _)
    (by intro s m h; ext; exact Subsingleton.elim _ _)

/-- The cover generates the maximal sieve. -/
theorem covers :
    Sieve.ofArrows (fun i => (cover i).left) (arrows cover) ∈
      (⊥ : GrothendieckTopology (Discrete Unit)) point.unop :=
  GrothendieckTopology.bot_covering.mpr
    (Sieve.id_mem_iff_eq_top.mp (Sieve.ofArrows_mk _ (arrows cover) ()))

/-- The ambient ring is a sheaf on the trivial site. -/
theorem sheaf : Presheaf.IsSheaf ⊥ (ring ⋙ forget CommRingCat) :=
  Presheaf.isSheaf_bot _

end Test

end SHIGURE.Conormal
