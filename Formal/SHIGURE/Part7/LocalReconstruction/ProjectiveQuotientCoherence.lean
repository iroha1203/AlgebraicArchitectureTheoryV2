import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCategory

/-! # Coherence of projective equation reconstruction under arbitrary coefficient maps

## Implementation notes

The comparisons on presentations are genuine isomorphisms of the original
quotient algebra sheaves. An identity extension need not have a definitionally
identical ambient module. The coefficient algebra comparisons are computed by
the tensor unit and cancellation isomorphisms. Their action on the original
classes detects both unit laws and associativity, including all nonflat towers.
Whiskering with the inverse reconstruction functors gives the local comparisons.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory CategoryTheory.Functor
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R]
  (S T : Type u) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

namespace Presentation

/-- A quotient isomorphism gives the contravariantly oriented isomorphism
in the actual semantic category. -/
def iso {P Q : Presentation R} (e : Q.Coord ≃ₐ[R] P.Coord) : P ≅ Q where
  hom := P.native Q e.toAlgHom
  inv := Q.native P e.symm.toAlgHom
  hom_inv_id := by
    rw [← native_comp, ← native_id]
    exact congrArg (P.native P) (AlgHom.ext fun x => e.apply_symm_apply x)
  inv_hom_id := by
    rw [← native_comp, ← native_id]
    exact congrArg (Q.native Q) (AlgHom.ext fun x => e.symm_apply_apply x)

/-- Project a comparison to the underlying substitution of coordinate classes. -/
theorem iso_hom {P Q : Presentation R} (e : Q.Coord ≃ₐ[R] P.Coord) :
    (iso e).hom = P.native Q e.toAlgHom := rfl

variable (P : Presentation R)

/-- Unit comparison on coordinate algebras, from the original to the extended algebra. -/
def unit : P.Coord ≃ₐ[R] (P.change R).Coord :=
  (Algebra.TensorProduct.lid R P.Coord).symm.trans (P.tensorEquiv R)

/-- The unit sends each original coordinate class to its specialization. -/
theorem unit_apply (x : P.Coord) : P.unit x = P.mapCoord R x :=
  P.tensorEquiv_one_tmul R x

/-- Comparison from a direct extension to two successive extensions. -/
def tower : (P.change T).Coord ≃ₐ[T] ((P.change S).change T).Coord :=
  (P.tensorEquiv T).symm.trans
    ((Algebra.TensorProduct.cancelBaseChange R S T T P.Coord).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) (P.tensorEquiv S)).trans
        ((P.change S).tensorEquiv T)))

/-- The two extensions specialize each original function in the same order. -/
theorem tower_apply (x : P.Coord) :
    P.tower S T (P.mapCoord T x) = (P.change S).mapCoord T (P.mapCoord S x) := by
  simp only [tower, AlgEquiv.trans_apply, tensorEquiv_symm_mapCoord,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change (P.change S).tensorEquiv T (1 ⊗ₜ[S] P.tensorEquiv S (1 ⊗ₜ[R] x)) = _
  rw [tensorEquiv_one_tmul, tensorEquiv_one_tmul]

/-- Both orders of specialization agree for each initially declared linear form. -/
theorem tower_coordinate (l : Module.Dual R P.ambient) :
    P.tower S T ((P.change T).coord (P.extendForm T l)) =
      ((P.change S).change T).coord ((P.change S).extendForm T (P.extendForm S l)) := by
  rw [← P.mapCoord_coord, tower_apply, P.mapCoord_coord, mapCoord_coord]

/-- The identity change can be removed in the first position. -/
theorem unit_first :
    (P.tower R S).toAlgHom = changeHom S P.unit.toAlgHom := by
  apply P.mapCoord_ext
  intro x
  rw [changeHom_mapCoord]
  exact (P.tower_apply R S x).trans (congrArg ((P.change R).mapCoord S) (P.unit_apply x).symm)

/-- It can also be removed in the second position. -/
theorem unit_second : (P.tower S S).toAlgHom = (P.change S).unit.toAlgHom := by
  apply P.mapCoord_ext
  intro x
  exact (P.tower_apply S S x).trans ((P.change S).unit_apply _).symm

/-- The two reassociations of three extensions agree on the complete algebra. -/
theorem tower_three (U : Type u) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
    [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U] :
    (changeHom U (P.tower S T).toAlgHom).comp (P.tower T U).toAlgHom =
      ((P.change S).tower T U).toAlgHom.comp (P.tower S U).toAlgHom := by
  apply P.mapCoord_ext
  intro x
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, tower_apply, changeHom_mapCoord]

/-- The unit is a natural isomorphism on all actual sheaf morphisms. -/
def unitIso (R : Type u) [CommRing R] :
    coefficients (R := R) R ≅ 𝟭 (Presentation R) :=
  NatIso.ofComponents (fun P => iso P.unit) (by
    intro P Q g
    obtain ⟨f, rfl⟩ := (P.native Q).surjective g
    simp only [coefficients_native, iso_hom, CategoryTheory.Functor.id_map,
      CategoryTheory.Functor.id_obj, coefficients_obj, ← native_comp]
    apply congrArg ((P.change R).native Q)
    apply AlgHom.ext
    intro x
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, unit_apply, changeHom_mapCoord])

/-- Composition comparison on all actual sheaf morphisms. -/
def towerIso :
    coefficients (R := R) S ⋙ coefficients T ≅ coefficients (R := R) T :=
  NatIso.ofComponents (fun P => iso (P.tower S T)) (by
    intro P Q g
    obtain ⟨f, rfl⟩ := (P.native Q).surjective g
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
      coefficients_native, iso_hom, coefficients_obj, ← native_comp]
    apply congrArg (((P.change S).change T).native (Q.change T))
    apply Q.mapCoord_ext
    intro x
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, tower_apply, changeHom_mapCoord])

end Presentation

namespace Domain

/-- Restricting tests is exactly the transport of semantic coefficient change. -/
theorem coefficients_eq :
    coefficients (R := R) S = assembly R ⋙ Presentation.coefficients S ⋙ reading S := by
  rw [← reading_coefficients, ← Functor.assoc, assembly_reading, Functor.id_comp]

/-- Unit comparison of the independent local graph tables. -/
def unitIso (R : Type u) [CommRing R] : coefficients (R := R) R ≅ 𝟭 (Domain R) :=
  eqToIso (coefficients_eq R) ≪≫
    isoWhiskerLeft (assembly R) (isoWhiskerRight (Presentation.unitIso R) (reading R)) ≪≫
    eqToIso (by rw [Functor.id_comp, assembly_reading])

omit [Algebra R T] [IsScalarTower R S T] in
/-- Restriction through the middle ring reads the semantic composite
even before comparing it to the extension along the composite map. -/
theorem two_restrictions :
    coefficients (R := R) S ⋙ coefficients T =
      assembly R ⋙ (Presentation.coefficients S ⋙ Presentation.coefficients T) ⋙ reading T := by
  rw [coefficients_eq S, coefficients_eq T, Functor.assoc, Functor.assoc,
    ← Functor.assoc (reading S) (assembly S), reading_assembly, Functor.id_comp,
    Functor.assoc (Presentation.coefficients S)]

/-- Successive restrictions of tests, compared through the canonical tensor
comparison on the assembled quotient morphisms. -/
def towerIso :
    coefficients (R := R) S ⋙ coefficients T ≅ coefficients (R := R) T :=
  eqToIso (two_restrictions S T) ≪≫
    isoWhiskerLeft (assembly R) (isoWhiskerRight (Presentation.towerIso S T) (reading T)) ≪≫
    eqToIso (coefficients_eq T).symm

end Domain

end

end SHIGURE.Reconstruction.ProjectiveEquation
