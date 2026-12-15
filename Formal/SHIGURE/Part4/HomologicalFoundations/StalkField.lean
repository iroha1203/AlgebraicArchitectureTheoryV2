import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Rational residue fields over the spectrum of a field (C.2) -/

noncomputable section
namespace SHIGURE.RationalPoint
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The stalk of the structure sheaf on the base at its unique point.
Every denominator is already a unit. -/
def baseStalk (y : Spec (CommRingCat.of k)) :
    k ≃+* (Spec (CommRingCat.of k)).presheaf.stalk y :=
  (IsLocalization.atUnits k y.asIdeal.primeCompl
    (S := (Spec.structureSheaf k).presheaf.stalk y)
    (fun x hx ↦ by aesop (add simp IsUnit.mem_submonoid_iff))).toRingEquiv

/-- Passing from a local field to its residue field is a bijection. -/
theorem residue_of_isField {R : Type*} [CommRing R] [IsLocalRing R] (h : IsField R) :
    Function.Bijective (residue R) :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by rw [ker_residue,
    isField_iff_maximalIdeal_eq.mp h]), residue_surjective⟩

/-- The actual base field acts through the stalk of the base, its residue,
and the map on residue fields at x. -/
def pointFieldEquiv (f : X ⟶ Spec (CommRingCat.of k)) (x : X)
    (hr : Function.Bijective (f.residueFieldMap x).hom) :
    k ≃+* ResidueField (X.presheaf.stalk x) :=
  let e := baseStalk (f x)
  let h := e.symm.isField (Field.toIsField k)
  (e.trans (RingEquiv.ofBijective _ (residue_of_isField h))).trans
    (RingEquiv.ofBijective (f.residueFieldMap x).hom hr)

/-- The base stalk maps bijectively to the residue field of a rational point. -/
theorem stalk_residue_bijective (f : X ⟶ Spec (CommRingCat.of k)) (x : X)
    (hr : Function.Bijective (f.residueFieldMap x).hom) :
    Function.Bijective ((residue (X.presheaf.stalk x)).comp (f.stalkMap x).hom) :=
  hr.comp (residue_of_isField ((baseStalk (f x)).symm.isField (Field.toIsField k)))

/-- The local finite presentation needed for the smooth locus follows
from local finite type over a field. -/
theorem finite_presentation (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation f := by
  constructor
  intro U hU V hV e
  letI : IsNoetherianRing ((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op U)) :=
    IsLocallyNoetherian.component_noetherian
      (X := Spec (CommRingCat.of k)) ⟨U, hU⟩
  exact RingHom.FinitePresentation.of_finiteType.mp (f.finiteType_appLE hU hV e)

end SHIGURE.RationalPoint
