import Formal.SHIGURE.Part4.HomologicalFoundations.FreeResolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The tensor complex computing Tor (Appendix C.3)

Implementation notes. Resolve the first argument. The second variable acts
by tensoring its morphisms with the identity in every degree. This matches
the order of the connecting map in Proposition C.10.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory

universe u
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}

/-- The functor tensoring the terms of a resolution on the right by M. -/
abbrev tensor (M : ModuleCat.{u} R) :=
  (tensoringRight (ModuleCat.{u} R)).obj M

/-- The chain complex in C.3 computing the derived tensor using P. -/
abbrev model (P : ProjectiveResolution X) (M : ModuleCat.{u} R) :=
  ((tensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

/-- Action in the second variable on the model of C.3. -/
abbrev modelMap (P : ProjectiveResolution X) {M N : ModuleCat.{u} R} (f : M ⟶ N) :=
  (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} R)).map f)
    (ComplexShape.down ℕ)).app P.complex

/-- C.3 uses the first variable for the free resolution, as in mathlib Tor'. -/
abbrev tor (X M : ModuleCat.{u} R) (n : ℕ) :=
  ((Tor' (ModuleCat.{u} R) n).obj X).obj M

/-- C.3, compute Tor with any projective resolution of the first variable. -/
def torIso (P : ProjectiveResolution X) (M : ModuleCat.{u} R) (n : ℕ) :
    tor X M n ≅ (model P M).homology n :=
  P.isoLeftDerivedObj (tensor M) n

/-- Compute the morphism of Tor in Proposition C.10 on the chosen complex. -/
theorem torIso_natural (P : ProjectiveResolution X) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).obj X).map f ≫ (torIso P N n).hom =
      (torIso P M n).hom ≫ HomologicalComplex.homologyMap (modelMap P f) n := by
  have h := ProjectiveResolution.leftDerived_app_eq
    ((tensoringRight (ModuleCat.{u} R)).map f) P n
  rw [Tor'_obj_map, h, Category.assoc, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- In every degree the coefficient map is the ordinary left tensor of f.
This is the termwise map used for the exact sequence in C.10. -/
theorem modelMap_f (P : ProjectiveResolution X) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (n : ℕ) :
    (modelMap P f).f n = (tensorLeft (P.complex.X n)).map f := rfl

/-- The model respects composition of coefficient homomorphisms. -/
theorem modelMap_comp (P : ProjectiveResolution X) {M N L : ModuleCat.{u} R}
    (f : M ⟶ N) (g : N ⟶ L) : modelMap P (f ≫ g) = modelMap P f ≫ modelMap P g := by
  ext n : 1
  rw [HomologicalComplex.comp_f, modelMap_f, modelMap_f, modelMap_f,
    CategoryTheory.Functor.map_comp]

/-- The zero coefficient homomorphism acts by zero on the model. -/
theorem modelMap_zero (P : ProjectiveResolution X) (M N : ModuleCat.{u} R) :
    modelMap P (0 : M ⟶ N) = 0 := by
  ext n : 1
  rw [modelMap_f, HomologicalComplex.zero_f, CategoryTheory.Functor.map_zero]

/-- The map of the chosen model along the first variable is the chain lift
under the identifications with Tor. -/
theorem torIso_first (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (M : ModuleCat.{u} R) (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).map f).app M ≫ (torIso Q M n).hom =
      (torIso P M n).hom ≫ HomologicalComplex.homologyMap
        (((tensor M).mapHomologicalComplex _).map (ProjectiveResolution.lift f P Q)) n :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q _
    (ProjectiveResolution.lift_commutes_zero f P Q) (tensor M) n

end SHIGURE.DerivedTensor
