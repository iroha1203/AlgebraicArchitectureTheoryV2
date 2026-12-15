import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel

/-!
# Flat change of the augmentation in Theorem 12.9

The degree-zero square factors into the naturality of tensoring a lifted
map of resolutions and the ordinary quotient square of (12.4).
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange
open MonoidalCategory (tensorLeft whisker_exchange_assoc)

universe u

/-- The two coefficient maps can be applied after augmentation in the
tensor model of Appendix C.3, for any two projective resolutions. -/
private theorem lift_tensor_zero {A : Type u} [CommRing A] {X Y M N Z : ModuleCat.{u} A}
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (f : X ⟶ Y) (g : M ⟶ N)
    (h : (tensorLeft Y).obj N ⟶ Z) :
    (tensor M).map ((ProjectiveResolution.lift f P Q).f 0) ≫
        (tensorLeft (Q.complex.X 0)).map g ≫ (tensor N).map (Q.π.f 0) ≫ h =
      (tensor M).map (P.π.f 0) ≫ (tensor M).map f ≫ (tensorLeft Y).map g ≫ h := by
  have exchange : (tensorLeft (Q.complex.X 0)).map g ≫ (tensor N).map (Q.π.f 0) ≫ h =
      (tensor M).map (Q.π.f 0) ≫ (tensorLeft Y).map g ≫ h :=
    whisker_exchange_assoc (Q.π.f 0) g h
  rw [exchange, ← Category.assoc, ← Functor.map_comp, ProjectiveResolution.lift_commutes_zero,
    Functor.map_comp, Category.assoc]

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- In each degree of (12.4), the comparison first distributes scalar
extension, then applies the lifted first map and the second quotient map. -/
theorem chainChange_f (n : ℕ) :
    (chainChange S I J).f n =
      (distribute S ((resolution (factor I)).complex.X n) (factor J)).hom ≫
        (tensor ((extend R S).obj (factor J))).map
          ((ProjectiveResolution.lift (factorIso S I).hom (resolved S (resolution (factor I)))
            (resolution (factor (imageIdeal S I)))).f n) ≫
        (tensorLeft ((resolution (factor (imageIdeal S I))).complex.X n)).map
          (factorIso S J).hom := rfl

/-- Flatness supplies the extended resolution in Theorem 12.9. Its map
to the new free resolution preserves the comparison to the classical
intersection already on zero-chains. -/
theorem chainChange_zero :
    (extend R S).map ((augment (resolution (factor I)) (ordinary I J)).f 0) ≫
        (sumIso S I J).hom =
      (chainChange S I J).f 0 ≫
        (augment (resolution (factor (imageIdeal S I)))
          (ordinary (imageIdeal S I) (imageIdeal S J))).f 0 := by
  rw [augment_zero, augment_zero, Functor.map_comp, Category.assoc, ordinary_change,
    ← Category.assoc]
  erw [distribute_first S ((resolution (factor I)).π.f 0) (factor J), Category.assoc]
  rw [chainChange_f, Category.assoc, Category.assoc]
  have h := lift_tensor_zero (resolved S (resolution (factor I)))
    (resolution (factor (imageIdeal S I))) (factorIso S I).hom (factorIso S J).hom
    (ordinary (imageIdeal S I) (imageIdeal S J)).hom
  rw [resolved_zero] at h
  exact congrArg ((distribute S ((resolution (factor I)).complex.X 0) (factor J)).hom ≫ ·) h.symm

end SHIGURE.LawIntersection
