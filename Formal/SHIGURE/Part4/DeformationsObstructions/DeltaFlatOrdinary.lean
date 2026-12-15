import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLift
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatZero
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorComplex

/-!
# Degree-zero Tor and the ordinary tensor under flat extension (Theorem 12.9)

The tensor comparison on zeroth homology is checked on the image of
every zero-cycle. The projection remains epic under extension.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory HomologicalComplex MonoidalCategory

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] {X : ModuleCat.{u} R} (P : ProjectiveResolution X) (M : ModuleCat.{u} R)

/-- Zero-degree homology comparison on a cycle in an extended complex. -/
theorem cycle_zero (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    let L := ((extend R S).mapHomologicalComplex _).obj K
    (extend R S).map (K.homologyπ 0) ≫ (homologyIso S K 0).hom =
      L.liftCycles ((extend R S).map (K.iCycles 0)) _ rfl (by simp) ≫ L.homologyπ 0 := by
  intro L
  letI := finiteLimits (R := R) S
  letI := Functor.additive_of_preserves_binary_products (extend R S)
  have h := extend_class (extend R S) K (i := 0) rfl (K.iCycles 0)
    (by simp) (by simp)
  have hi : K.liftCycles (K.iCycles 0) _ rfl (by simp) = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles 0), liftCycles_i, Category.id_comp]
  rw [hi, Category.id_comp] at h
  exact h

/-- On the resolution, augmentation after distribution is the extension
of augmentation followed by the ordinary tensor comparison. -/
theorem ordinary_square :
    (extend R S).map (zeroIso P M).hom ≫ (distribute S X M).hom =
      (homologyIso S (model P M) 0).hom ≫ homologyMap (complexIso S P M).hom 0 ≫
        (zeroIso (resolved S P) ((extend R S).obj M)).hom := by
  rw [← cancel_epi ((extend R S).map ((model P M).homologyπ 0)),
    ← Category.assoc, ← Functor.map_comp, zero_on_cycles, Functor.map_comp, Category.assoc]
  erw [distribute_first S (P.π.f 0) M]
  rw [← Category.assoc _ (homologyIso S _ _).hom, cycle_zero]
  rw [Category.assoc, homologyπ_naturality_assoc, zero_on_cycles, cyclesMap_i_assoc,
    liftCycles_i_assoc, complexIso_hom, resolved_zero]

/-- The comparison of zeroth Tor is the usual tensor isomorphism. -/
theorem torChange_zero :
    (extend R S).map (torZeroIso X M).hom ≫ (distribute S X M).hom =
      (torChange S P M 0).hom ≫ (torZeroIso ((extend R S).obj X) ((extend R S).obj M)).hom := by
  rw [← zero_any P M, ← zero_any (resolved S P) _, Functor.map_comp, Category.assoc]
  rw [ordinary_square]
  simp only [torChange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

end SHIGURE.DerivedTensor.FlatChange
