import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalUnit

/-! # A nontrivial translation in the fiber of the zero section -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Test
open SiteCech SiteCech.Kernel Opposite

/-- Zero is a genuine lift in the ring quotient. -/
def base : Fiber (additiveMap (two.pi ⊥ sheaf)) (W := point.unop) 0 :=
  ⟨0,map_zero _⟩

/-- The specified obstruction of Theorem 12.13 vanishes by the zero lift. -/
theorem lifts : two.connecting ⊥ sheaf nerve 0 = 0 :=
  (two.criterion ⊥ sheaf nerve covers 0).mpr ⟨0,map_zero _⟩

/-- The two different lifts are connected by the class of the infinitesimal. -/
theorem moves :
    ∃ a, ((two.action ⊥ sheaf nerve covers ⟨base⟩).vadd a base).val =
      infinitesimal ∧ infinitesimal ≠ base.val := by
  obtain ⟨y,⟨_,hy⟩,_⟩ := nonzero_class
  let e := global nerve _ covers (two.conormal_sheaf ⊥)
  refine ⟨e y,?_,nilpotent.1⟩
  change (0 : (additive (((two.generated ⊥).square ⊥).quotient ⊥)).obj point) +
    ((two.generated ⊥).iota ⊥ (local_bot _) (local_bot _)).app point
      (e.symm (e y)) = _
  rw [e.symm_apply_apply,zero_add,hy]

end Test

end SHIGURE.Conormal
