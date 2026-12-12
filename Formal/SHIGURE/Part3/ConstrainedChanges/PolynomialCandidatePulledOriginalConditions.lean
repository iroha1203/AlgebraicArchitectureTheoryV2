import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPrescribedCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePrescribedCoordinate
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePulledOriginalTest
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraCoefficientIso

/-! # Allowed coordinates and extra conditions along the affine legs of Theorem 8.6 -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (fixed : OriginalExtraCoordinates P T)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)

/-- Definition 8.5 fixes section values. In a restricted test frame these
entries are pulled from the same original scheme, along the composite leg. -/
theorem allowed_coordinate_pullback (allowed : OriginalAffineTest.Allowed A t fixed)
    {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Spec (.of R)) (i : fixed.labels) :
    ((A.framedExtraTest t).pullback f).readout.coordinates i.val =
      (f ≫ q).appTop.hom (fixed.value i) := by
  let X := extraTestOver (T := T) q
  let Z : Over (Spec (.of k)) := Over.mk (f ≫ X.hom)
  let g : Z ⟶ X := Over.homMk f rfl
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra X
  letI : Algebra k Γ(Y, ⊤) := SHIGURE.globalSectionsAlgebra Z
  let φ : Γ(Spec (.of R), ⊤) →ₐ[k] Γ(Y, ⊤) := SHIGURE.globalSectionsMap g
  exact (A.framedExtraTest t).coordinate_eq_pullback_prescribed q f φ rfl i.val (fixed.value i)
    (A.allowed_hasOriginalFixedCoordinates t fixed allowed i)

variable {S : Type u} [CommRing S] (f : Spec (.of S) ⟶ Spec (.of R))

/-- In the original test over the composite, every prescribed value is
the restriction of the original global section in Definition 8.5. -/
theorem pulledOriginalTest_allowed (allowed : OriginalAffineTest.Allowed A t fixed) :
    OriginalAffineTest.Allowed A (A.pulledOriginalTest t f) fixed := by
  letI : Algebra k Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) (f ≫ q))
  letI : Algebra k S := (extraTestScalarMap (T := T) (f ≫ q)).toAlgebra
  let φ := extraTestΓSpecAlgHom (T := T) (f ≫ q)
  let data := ((A.framedExtraTest t).pullback f).readout
  have read := (congrArg (fun x : P.RawData Γ(Spec (.of S), ⊤) => x.mapCoefficients φ)
    (A.pulledOriginalTest_readout t f)).trans (A.framedExtraTest_readout (A.pulledOriginalTest t f))
  intro i hi
  exact (congrArg (fun x : P.RawData S => x.coordinates i) read).symm.trans
    ((congrFun (data.mapCoefficients_coordinates φ) i).trans
      (congrArg φ (A.allowed_coordinate_pullback fixed t allowed f ⟨i, hi⟩)))

/-- Align the structural maps before using the simultaneous readout
comparison and the scalar equivalence in Theorem 8.6. -/
theorem pulledOriginalTest_extra_iff :
    (letI : Algebra k Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsAlgebra (Over.mk (f ≫ q ≫ T.hom))
     ((A.framedExtraTest t).pullback f).readout.OriginalExtraConditions) ↔
       OriginalAffineTest.ExtraConditions A (A.pulledOriginalTest t f) := by
  have assoc := congrArg (fun g : Spec (.of S) ⟶ Spec (.of k) =>
    letI : Algebra k Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsAlgebra (Over.mk g)
    ((A.framedExtraTest t).pullback f).readout.OriginalExtraConditions) (Category.assoc f q T.hom).symm
  refine (iff_of_eq assoc).trans ?_
  rw [A.pulledOriginalTest_readout t f]
  exact A.framedExtraConditions_iff (A.pulledOriginalTest t f)

/-- Arbitrary affine restrictions of a valid original test are valid. -/
theorem pulledOriginalTest_extra (h : OriginalAffineTest.ExtraConditions A t) :
    OriginalAffineTest.ExtraConditions A (A.pulledOriginalTest t f) := by
  let X := extraTestOver (T := T) q
  let Y : Over (Spec (.of k)) := Over.mk (f ≫ X.hom)
  let g : Y ⟶ X := Over.homMk f rfl
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra X
  letI : Algebra k Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsAlgebra Y
  let φ : Γ(Spec (.of R), ⊤) →ₐ[k] Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsMap g
  apply (A.pulledOriginalTest_extra_iff t f).mp
  rw [(A.framedExtraTest t).readout_pullback f φ rfl]
  exact (A.framedExtraConditions_of_scalar t h).mapCoefficients φ

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
