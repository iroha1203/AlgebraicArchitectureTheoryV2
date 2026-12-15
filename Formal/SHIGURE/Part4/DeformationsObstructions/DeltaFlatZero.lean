import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# The zeroth Tor isomorphism on any resolution (Theorem 12.9)

Evaluation on cycles connects the canonical tensor identification in
Appendix C.3 to the augmentation of the extended resolution.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory MonoidalCategory HomologicalComplex
universe u

variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (M : ModuleCat.{u} R)

/-- Compute the zeroth homology isomorphism on cycles by augmentation. -/
theorem zero_on_cycles :
    (model P M).homologyπ 0 ≫ (zeroIso P M).hom =
      (model P M).iCycles 0 ≫ (tensor M).map (P.π.f 0) := by
  change _ ≫ (model P M).homologyι 0 ≫ P.fromLeftDerivedZero' (tensor M) = _
  rw [homology_π_ι_assoc, P.pOpcycles_comp_fromLeftDerivedZero']

/-- A lift of a first-variable morphism commutes with the two augmentations
on zeroth homology. -/
theorem zero_lift (f : X ⟶ Y) :
    homologyMap (((tensor M).mapHomologicalComplex _).map
      (ProjectiveResolution.lift f P Q)) 0 ≫ (zeroIso Q M).hom =
    (zeroIso P M).hom ≫ (tensor M).map f := by
  rw [← cancel_epi ((model P M).homologyπ 0), homologyπ_naturality_assoc,
    zero_on_cycles, ← Category.assoc _ (zeroIso P M).hom, zero_on_cycles,
    ← Category.assoc, cyclesMap_i, Category.assoc, Category.assoc]
  apply congrArg ((model P M).iCycles 0 ≫ ·)
  exact ((tensor M).map_commSq (CommSq.mk (ProjectiveResolution.lift_commutes_zero f P Q))).w

/-- The standard comparison in degree zero works with the given resolution. -/
theorem zero_any :
    (torIso P M 0).hom ≫ (zeroIso P M).hom = (torZeroIso X M).hom := by
  have h := torIso_first (𝟙 X) P (resolution X) M 0
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [torZeroIso, Iso.trans_hom, h, Category.assoc, zero_lift,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

end SHIGURE.DerivedTensor.FlatChange
