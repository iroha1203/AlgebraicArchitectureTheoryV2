import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Extending projective resolutions along flat ring maps (Theorem 12.9)

Implementation notes. Equip S with the R-algebra structure of the given
ring map. The extension functor is left adjoint to an exact restriction
functor, hence preserves projective objects. Flatness supplies exactness
of extension itself, with no faithful flatness assumption.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory Limits HomologicalComplex

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- Scalar extension on the actual module category. -/
abbrev extend (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S] :=
  ModuleCat.extendScalars.{u,u,u} (algebraMap R S)

/-- Extension sends projectives to projectives even without flatness. -/
theorem projectives : (extend R S).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))

variable [Module.Flat R S]

/-- The left adjoint also preserves finite limits for a flat algebra. -/
theorem finiteLimits : PreservesFiniteLimits (extend R S) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The flat scalar extension of a chosen projective resolution. -/
def resolved {X : ModuleCat.{u} R} (P : ProjectiveResolution X) :
    ProjectiveResolution ((extend R S).obj X) := by
  letI := projectives (R := R) S
  letI := finiteLimits (R := R) S
  letI := Functor.additive_of_preserves_binary_products (extend R S)
  exact (extend R S).mapProjectiveResolution P

/-- The extended resolution uses the extended differential in every degree. -/
theorem resolved_complex {X : ModuleCat.{u} R} (P : ProjectiveResolution X) :
    (resolved S P).complex = ((extend R S).mapHomologicalComplex _).obj P.complex := rfl

/-- The augmentation on degree zero is the image of the given augmentation. -/
theorem resolved_zero {X : ModuleCat.{u} R} (P : ProjectiveResolution X) :
    (resolved S P).π.f 0 = (extend R S).map (P.π.f 0) := by
  simp [resolved]

end SHIGURE.DerivedTensor.FlatChange
