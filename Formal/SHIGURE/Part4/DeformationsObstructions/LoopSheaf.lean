import Formal.SHIGURE.Part4.DeformationsObstructions.LoopPresheaf
import Mathlib.Algebra.Category.Grp.Limits

/-! # The group-valued sheaf in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C]
namespace Local

/-- The group-valued sheaf of automorphisms, for the usual common
universe of domains and coefficients. -/
def automorphisms (L : Local.{u,v,r,max u v} C)
    (J : GrothendieckTopology C) (h : Presheaf.IsSheaf J L.arrows) :
    Sheaf J GrpCat.{max u v} :=
  ⟨L.groups,(Presheaf.isSheaf_iff_isSheaf_forget J _ (forget GrpCat)).mpr (L.sheaf J h)⟩

end Local

end SHIGURE.Banded.Loop
