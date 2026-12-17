import Formal.SHIGURE.Part4.Ariadne.PathPullArrows

/-! # Equivalence to a discrete three-point groupoid in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- Forget the two rigid objects, remembering the actual shared comparison. -/
def readSeam : Ordinary ⥤ Discrete F where
  obj a := Discrete.mk (seam a)
  map f := eqToHom (congrArg Discrete.mk (seam_arrow f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The inverse selects the unique local objects and the given comparison. -/
def putSeam : Discrete F ⥤ Ordinary := Discrete.functor crossing

/-- The ordinary pullback has no further morphisms or identifications. -/
def ordinaryEquivalence : Ordinary ≌ Discrete F :=
  CategoryTheory.Equivalence.mk readSeam putSeam
    (NatIso.ofComponents
      (fun a => eqToIso (seamEquiv.symm_apply_apply a).symm)
      (by intro a b f; exact (ordinary_thin _ _).allEq _ _))
    (Discrete.natIso (fun i => eqToIso (congrArg Discrete.mk (seam_crossing i.as))))

end SHIGURE.Ariadne.TwoStep
