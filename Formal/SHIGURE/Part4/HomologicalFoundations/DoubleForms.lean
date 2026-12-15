import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleTower
import Formal.SHIGURE.Part4.HomologicalFoundations.TransNatural
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Three functors of differentials on towers over a fixed target (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Tower
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Forms of the first stage with coefficients in A. -/
def lower : Tower A ⥤ ModuleCat.{u} A where
  obj T :=
    letI := (T.aug.comp T.base).toAlgebra
    ModuleCat.of A (Forms k T.P A)
  map {T U} f :=
    letI := (T.aug.comp T.base).toAlgebra
    letI := (U.aug.comp U.base).toAlgebra
    ModuleCat.ofHom (onForms A (RingHom.id k) f.left.toRingHom f.left.commutes (over_left f))
  map_id T := by
    letI := (T.aug.comp T.base).toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_id (k := k) (P := T.P) A)
  map_comp {T U V} f g := by
    letI := (T.aug.comp T.base).toAlgebra
    letI := (U.aug.comp U.base).toAlgebra
    letI := (V.aug.comp V.base).toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_comp A (RingHom.id k) f.left.toRingHom
      f.left.commutes (over_left f) (RingHom.id k) g.left.toRingHom
      g.left.commutes (over_left g)).symm

/-- Forms of the second stage relative to k. -/
def absolute : Tower A ⥤ ModuleCat.{u} A where
  obj T :=
    letI := T.aug.toAlgebra
    ModuleCat.of A (Forms k T.Q A)
  map {T U} f :=
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    ModuleCat.ofHom (onForms A (RingHom.id k) f.right.toRingHom f.right.commutes f.over)
  map_id T := by
    letI := T.aug.toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_id (k := k) (P := T.Q) A)
  map_comp {T U V} f g := by
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    letI := V.aug.toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_comp A (RingHom.id k) f.right.toRingHom
      f.right.commutes f.over (RingHom.id k) g.right.toRingHom g.right.commutes g.over).symm

/-- Forms of the second stage relative to the first. -/
def relative : Tower A ⥤ ModuleCat.{u} A where
  obj T :=
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    ModuleCat.of A (Forms T.P T.Q A)
  map {T U} f :=
    letI := T.base.toAlgebra
    letI := U.base.toAlgebra
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    ModuleCat.ofHom (onForms A f.left.toRingHom f.right.toRingHom f.square f.over)
  map_id T := by
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_id (k := T.P) (P := T.Q) A)
  map_comp {T U V} f g := by
    letI := T.base.toAlgebra
    letI := U.base.toAlgebra
    letI := V.base.toAlgebra
    letI := T.aug.toAlgebra
    letI := U.aug.toAlgebra
    letI := V.aug.toAlgebra
    exact congrArg ModuleCat.ofHom (onForms_comp A f.left.toRingHom f.right.toRingHom
      f.square f.over g.left.toRingHom g.right.toRingHom g.square g.over).symm

end SHIGURE.Transitivity.Tower
