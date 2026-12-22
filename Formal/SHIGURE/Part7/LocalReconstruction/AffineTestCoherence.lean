import Formal.SHIGURE.Part7.LocalReconstruction.AffineAssemblySquares

/-! # Coefficient comparisons for the equivalences on algebra tests

## Implementation notes

Theorem 22.2a requires compatibility with the chosen identity and
composition comparisons. We use the restriction functors on the finite
tables themselves. On the semantic side, the identity and composition
equalities include contravariance of the spectrum. Each displayed
equation compares natural isomorphisms on whole categories.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry SHIGURE.Copying

universe u

noncomputable section

variable {R S D : CommRingCat.{u}}

section Primitive

variable (σ : Signature.{u})

/-- Change along the identity ring map fixes the relative primitive models. -/
theorem scheme_change_id (R : CommRingCat.{u}) :
    restrictStructureFunctor σ (Spec.map (𝟙 R)) = 𝟭 _ := by
  rw [Spec.map_id, restrictStructureFunctor_id]

/-- Two successive restrictions to relative test schemes act by the composite. -/
theorem scheme_change_comp (f : R ⟶ S) (g : S ⟶ D) :
    restrictStructureFunctor σ (Spec.map f) ⋙ restrictStructureFunctor σ (Spec.map g) =
      restrictStructureFunctor σ (Spec.map (f ≫ g)) := by
  rw [Spec.map_comp, restrictStructureFunctor_comp]

/-- The inverse comparison before imposing any Laws or splitting conditions. -/
def pull_assembly (f : R ⟶ S) :
    pull σ f ⋙ (reconstruction S σ).inverse ≅
      (reconstruction R σ).inverse ⋙ restrictStructureFunctor σ (Spec.map f) :=
  assemblySquare (reconstruction R σ) (reconstruction S σ)
    (restrictStructureFunctor σ (Spec.map f)) (pull σ f) (reading_pull σ f)

/-- Identity change on primitive tables retains the unit of the reading square. -/
theorem readTests_id (R : CommRingCat.{u}) :
    eqToIso (reading_pull σ (𝟙 R)) ≪≫
        isoWhiskerRight (eqToIso (scheme_change_id σ R)) (readTests σ R) =
      isoWhiskerLeft (readTests σ R) (eqToIso (pull_id σ R)) :=
  readingSquare_id (readTests σ R) _ _ (reading_pull σ (𝟙 R))
    (scheme_change_id σ R) (pull_id σ R)

/-- The unit isomorphism of assembly on primitive tables is exactly the prescribed one. -/
theorem pull_assembly_id (R : CommRingCat.{u}) :
    pull_assembly σ (𝟙 R) ≪≫
        isoWhiskerLeft (reconstruction R σ).inverse (eqToIso (scheme_change_id σ R)) =
      isoWhiskerRight (eqToIso (pull_id σ R)) (reconstruction R σ).inverse :=
  assemblySquare_id (reconstruction R σ) _ _ (reading_pull σ (𝟙 R))
    (scheme_change_id σ R) (pull_id σ R)

/-- Reading primitive tables after a composite agrees with both successive readings. -/
theorem readTests_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerLeft (readTests σ R) (eqToIso (pull_comp σ f g)) ≪≫
        eqToIso (reading_pull σ (f ≫ g)) =
      (Functor.associator (readTests σ R) (pull σ f) (pull σ g)).symm ≪≫
        isoWhiskerRight (eqToIso (reading_pull σ f)) (pull σ g) ≪≫
        Functor.associator (restrictStructureFunctor σ (Spec.map f)) (readTests σ S) (pull σ g) ≪≫
        isoWhiskerLeft (restrictStructureFunctor σ (Spec.map f)) (eqToIso (reading_pull σ g)) ≪≫
        (Functor.associator (restrictStructureFunctor σ (Spec.map f))
          (restrictStructureFunctor σ (Spec.map g))
          (readTests σ D)).symm ≪≫
        isoWhiskerRight (eqToIso (scheme_change_comp σ f g)) (readTests σ D) :=
  readingSquare_comp (readTests σ R) (readTests σ S) (readTests σ D)
    _ _ (reading_pull σ f) _ _ (reading_pull σ g) _ _ (reading_pull σ (f ≫ g))
    (scheme_change_comp σ f g) (pull_comp σ f g)

/-- The composite assembly square on primitive tables is the paste of the original squares. -/
theorem pull_assembly_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerRight (eqToIso (pull_comp σ f g)) (reconstruction D σ).inverse ≪≫
        pull_assembly σ (f ≫ g) =
      isoWhiskerLeft (pull σ f) (pull_assembly σ g) ≪≫
        isoWhiskerRight (pull_assembly σ f) (restrictStructureFunctor σ (Spec.map g)) ≪≫
        isoWhiskerLeft (reconstruction R σ).inverse (eqToIso (scheme_change_comp σ f g)) :=
  assemblySquare_comp (reconstruction R σ) (reconstruction S σ) (reconstruction D σ)
    _ _ (reading_pull σ f) _ _ (reading_pull σ g) _ _ (reading_pull σ (f ≫ g))
    (scheme_change_comp σ f g) (pull_comp σ f g)

end Primitive

variable (T : Theory.{u})

/-- Identity change on Law models retains the unit of the reading square. -/
theorem law_reading_id (R : CommRingCat.{u}) :
    eqToIso (law_reading_pull T (𝟙 R)) ≪≫
        isoWhiskerRight (eqToIso (changeLaws_id T R)) (modelEquivalence R T).functor =
      isoWhiskerLeft (modelEquivalence R T).functor (eqToIso (pullLaws_id T R)) :=
  readingSquare_id (modelEquivalence R T).functor _ _ (law_reading_pull T (𝟙 R))
    (changeLaws_id T R) (pullLaws_id T R)

/-- The unit isomorphism of assembly on Law models is exactly the prescribed one. -/
theorem pullLaws_assembly_id (R : CommRingCat.{u}) :
    pullLaws_assembly T (𝟙 R) ≪≫
        isoWhiskerLeft (modelEquivalence R T).inverse (eqToIso (changeLaws_id T R)) =
      isoWhiskerRight (eqToIso (pullLaws_id T R)) (modelEquivalence R T).inverse :=
  assemblySquare_id (modelEquivalence R T) _ _ (law_reading_pull T (𝟙 R))
    (changeLaws_id T R) (pullLaws_id T R)

/-- Reading Law models after a composite agrees with both successive readings. -/
theorem law_reading_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerLeft (modelEquivalence R T).functor (eqToIso (pullLaws_comp T f g)) ≪≫
        eqToIso (law_reading_pull T (f ≫ g)) =
      (Functor.associator (modelEquivalence R T).functor (pullLaws T f) (pullLaws T g)).symm ≪≫
        isoWhiskerRight (eqToIso (law_reading_pull T f)) (pullLaws T g) ≪≫
        Functor.associator (changeLaws T f) (modelEquivalence S T).functor (pullLaws T g) ≪≫
        isoWhiskerLeft (changeLaws T f) (eqToIso (law_reading_pull T g)) ≪≫
        (Functor.associator (changeLaws T f) (changeLaws T g)
          (modelEquivalence D T).functor).symm ≪≫
        isoWhiskerRight (eqToIso (changeLaws_comp T f g)) (modelEquivalence D T).functor :=
  readingSquare_comp (modelEquivalence R T).functor (modelEquivalence S T).functor
    (modelEquivalence D T).functor
    _ _ (law_reading_pull T f) _ _ (law_reading_pull T g) _ _ (law_reading_pull T (f ≫ g))
    (changeLaws_comp T f g) (pullLaws_comp T f g)

/-- The composite assembly square on Law models is the paste of the original squares. -/
theorem pullLaws_assembly_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerRight (eqToIso (pullLaws_comp T f g)) (modelEquivalence D T).inverse ≪≫
        pullLaws_assembly T (f ≫ g) =
      isoWhiskerLeft (pullLaws T f) (pullLaws_assembly T g) ≪≫
        isoWhiskerRight (pullLaws_assembly T f) (changeLaws T g) ≪≫
        isoWhiskerLeft (modelEquivalence R T).inverse (eqToIso (changeLaws_comp T f g)) :=
  assemblySquare_comp (modelEquivalence R T) (modelEquivalence S T) (modelEquivalence D T)
    _ _ (law_reading_pull T f) _ _ (law_reading_pull T g) _ _ (law_reading_pull T (f ≫ g))
    (changeLaws_comp T f g) (pullLaws_comp T f g)

/-- The identity comparison for restrictions of the original split structures. -/
theorem copying_change_id (R : CommRingCat.{u}) :
    restrictCopyingCoefficients T (Spec.map (𝟙 R)) = 𝟭 _ := by
  rw [Spec.map_id, restrictCopyingCoefficients_id]

/-- Composition on the semantic copying category includes the original base transport. -/
theorem copying_change_comp (f : R ⟶ S) (g : S ⟶ D) :
    restrictCopyingCoefficients T (Spec.map f) ⋙ restrictCopyingCoefficients T (Spec.map g) =
      restrictCopyingCoefficients T (Spec.map (f ≫ g)) := by
  rw [Spec.map_comp, restrictCopyingCoefficients_comp]

/-- Identity change on copying models retains the unit of the reading square. -/
theorem copying_reading_id (R : CommRingCat.{u}) :
    eqToIso (copying_reading_pull T (𝟙 R)) ≪≫
        isoWhiskerRight (eqToIso (copying_change_id T R)) (copyingEquivalence R T).functor =
      isoWhiskerLeft (copyingEquivalence R T).functor (eqToIso (pullCopying_id T R)) :=
  readingSquare_id (copyingEquivalence R T).functor _ _ (copying_reading_pull T (𝟙 R))
    (copying_change_id T R) (pullCopying_id T R)

/-- The unit isomorphism of assembly on copying models is exactly the prescribed one. -/
theorem pullCopying_assembly_id (R : CommRingCat.{u}) :
    pullCopying_assembly T (𝟙 R) ≪≫
        isoWhiskerLeft (copyingEquivalence R T).inverse (eqToIso (copying_change_id T R)) =
      isoWhiskerRight (eqToIso (pullCopying_id T R)) (copyingEquivalence R T).inverse :=
  assemblySquare_id (copyingEquivalence R T) _ _ (copying_reading_pull T (𝟙 R))
    (copying_change_id T R) (pullCopying_id T R)

/-- Reading copying models after a composite agrees with both successive readings. -/
theorem copying_reading_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerLeft (copyingEquivalence R T).functor (eqToIso (pullCopying_comp T f g)) ≪≫
        eqToIso (copying_reading_pull T (f ≫ g)) =
      (Functor.associator (copyingEquivalence R T).functor
        (pullCopying T f) (pullCopying T g)).symm ≪≫
        isoWhiskerRight (eqToIso (copying_reading_pull T f)) (pullCopying T g) ≪≫
        Functor.associator (restrictCopyingCoefficients T (Spec.map f))
          (copyingEquivalence S T).functor (pullCopying T g) ≪≫
        isoWhiskerLeft (restrictCopyingCoefficients T (Spec.map f))
          (eqToIso (copying_reading_pull T g)) ≪≫
        (Functor.associator (restrictCopyingCoefficients T (Spec.map f))
          (restrictCopyingCoefficients T (Spec.map g))
          (copyingEquivalence D T).functor).symm ≪≫
        isoWhiskerRight (eqToIso (copying_change_comp T f g)) (copyingEquivalence D T).functor :=
  readingSquare_comp (copyingEquivalence R T).functor (copyingEquivalence S T).functor
    (copyingEquivalence D T).functor
    _ _ (copying_reading_pull T f) _ _ (copying_reading_pull T g)
    _ _ (copying_reading_pull T (f ≫ g))
    (copying_change_comp T f g) (pullCopying_comp T f g)

/-- The composite assembly square on copying models is the paste of the original squares. -/
theorem pullCopying_assembly_comp (f : R ⟶ S) (g : S ⟶ D) :
    isoWhiskerRight (eqToIso (pullCopying_comp T f g)) (copyingEquivalence D T).inverse ≪≫
        pullCopying_assembly T (f ≫ g) =
      isoWhiskerLeft (pullCopying T f) (pullCopying_assembly T g) ≪≫
        isoWhiskerRight (pullCopying_assembly T f) (restrictCopyingCoefficients T (Spec.map g)) ≪≫
        isoWhiskerLeft (copyingEquivalence R T).inverse (eqToIso (copying_change_comp T f g)) :=
  assemblySquare_comp (copyingEquivalence R T) (copyingEquivalence S T) (copyingEquivalence D T)
    _ _ (copying_reading_pull T f) _ _ (copying_reading_pull T g)
    _ _ (copying_reading_pull T (f ≫ g))
    (copying_change_comp T f g) (pullCopying_comp T f g)

end

end SHIGURE.Reconstruction.AffineTests
