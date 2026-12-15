import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# An additive functor commutes with normalization (C.3)

The inclusion splits the Dold–Kan idempotent. Its image under an additive
functor and the inclusion after applying that functor split the same
idempotent. This avoids imposing flatness on the other algebra.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory CategoryTheory.Category AlgebraicTopology AlgebraicTopology.DoldKan

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] (X : SimplicialObject C)

/-- The terms agree definitionally, and the differentials by additivity. -/
private def alternatingIso :
    (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj ((alternatingFaceMapComplex C).obj X) ≅
      (alternatingFaceMapComplex D).obj (X ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : j + 1 = i)
    simp only [Iso.refl_hom, id_comp, comp_id, Functor.mapHomologicalComplex_obj_d,
      alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Functor.map_sum,
      Functor.map_zsmul]
    rfl)

/-- The comparison respects the projector, degree by degree. -/
private theorem map_projector :
    (G.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (PInfty : (alternatingFaceMapComplex C).obj X ⟶ _) ≫ (alternatingIso G X).hom =
      (alternatingIso G X).hom ≫ PInfty := by
  ext n
  simp only [HomologicalComplex.comp_f, alternatingIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.refl_hom,
    Functor.mapHomologicalComplex_map_f]
  erw [comp_id, id_comp]
  exact (map_PInfty_f G X n).symm

/-- Transport splittings across an isomorphism intertwining their projectors. -/
private def compareSplittings {E : Type*} [Category* E] {A B U V : E}
    (i : A ⟶ U) (p : U ⟶ A) (j : B ⟶ V) (q : V ⟶ B)
    (hi : i ≫ p = 𝟙 _) (hj : j ≫ q = 𝟙 _) (e : U ≅ V)
    (h : (p ≫ i) ≫ e.hom = e.hom ≫ (q ≫ j)) : A ≅ B where
  hom := i ≫ e.hom ≫ q
  inv := j ≫ e.inv ≫ p
  hom_inv_id := by
    rw [assoc, assoc, ← assoc q, ← assoc e.hom, ← h]
    rw [assoc (p ≫ i), Iso.hom_inv_id_assoc, ← assoc i, ← assoc i, hi, id_comp, hi]
  inv_hom_id := by
    rw [assoc, assoc, ← assoc p, ← assoc (p ≫ i), h]
    simp [← assoc, hj]

/-- The normalized complex commutes with any additive functor, even when
the functor does not preserve arbitrary kernels. -/
def normalizedMapIso :
    (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj ((normalizedMooreComplex C).obj X) ≅
      (normalizedMooreComplex D).obj (X ⋙ G) := by
  let F := G.mapHomologicalComplex (ComplexShape.down ℕ)
  refine compareSplittings (F.map (inclusionOfMooreComplexMap X))
    (F.map (PInftyToNormalizedMooreComplex X)) (inclusionOfMooreComplexMap (X ⋙ G))
    (PInftyToNormalizedMooreComplex (X ⋙ G)) ?_
    (splitMonoInclusionOfMooreComplexMap _).id (alternatingIso G X) ?_
  · rw [← F.map_comp]
    exact (congrArg F.map (splitMonoInclusionOfMooreComplexMap X).id).trans (F.map_id _)
  · rw [← F.map_comp, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
      PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    exact map_projector G X

end SHIGURE.PolynomialResolution
