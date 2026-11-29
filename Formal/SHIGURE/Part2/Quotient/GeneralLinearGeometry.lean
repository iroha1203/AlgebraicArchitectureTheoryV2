import Formal.SHIGURE.Part2.Quotient.SchemeTorsors
import Formal.SHIGURE.Part2.AffineFoundations
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The general linear group as an affine smooth group scheme

## Implementation notes
The matrix-coordinate algebra is localized at its determinant, as in 6.4.
Its points on every test scheme are constructed by the Γ–Spec adjunction
and the universal property of localization. The native group object is
transported from these matrix groups by representability, so its laws and
multiplication are those of actual invertible matrices.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section
universe u

/-- The polynomial entries of the universal square matrix in 6.4. -/
private abbrev MatrixCoordinates (k : CommRingCat.{u}) (n : ℕ) :=
  MvPolynomial (Fin n × Fin n) k

/-- The actual universal matrix, including its empty square matrix. -/
private def coordinateMatrix (k : CommRingCat.{u}) (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatrixCoordinates k n) :=
  fun i j => MvPolynomial.X (i, j)

/-- The determinant localization presenting the general linear scheme. -/
private abbrev GeneralLinearCoordinates (k : CommRingCat.{u}) (n : ℕ) :=
  Localization.Away (coordinateMatrix k n).det

/-- The image matrix of a homomorphism from the localized coordinate ring. -/
private def coordinatePoint (k : CommRingCat.{u}) (n : ℕ)
    {A : Type u} [CommRing A] [Algebra k A]
    (f : GeneralLinearCoordinates k n →ₐ[k] A) :
    Matrix.GeneralLinearGroup (Fin n) A :=
  Matrix.GeneralLinearGroup.mk''
    (fun i j => f (algebraMap (MatrixCoordinates k n) (GeneralLinearCoordinates k n)
      (MvPolynomial.X (i, j)))) (by
        have h := (IsLocalization.Away.algebraMap_isUnit
          (S := GeneralLinearCoordinates k n) (coordinateMatrix k n).det).map f
        change IsUnit ((f.toRingHom.comp
          (algebraMap (MatrixCoordinates k n) (GeneralLinearCoordinates k n)))
          (coordinateMatrix k n).det) at h
        rw [RingHom.map_det] at h
        exact h)

/-- Invertible matrices give evaluation homomorphisms on the localization. -/
private def coordinateEvaluation (k : CommRingCat.{u}) (n : ℕ)
    {A : Type u} [CommRing A] [Algebra k A]
    (a : Matrix.GeneralLinearGroup (Fin n) A) :
    GeneralLinearCoordinates k n →ₐ[k] A := by
  let f : MatrixCoordinates k n →ₐ[k] A := MvPolynomial.aeval (fun ij => a ij.1 ij.2)
  have h : IsUnit (f (coordinateMatrix k n).det) := by
    rw [f.map_det]
    change IsUnit (Matrix.det (fun i j => f (MvPolynomial.X (i, j))))
    simpa only [f, MvPolynomial.aeval_X] using a.det.isUnit
  exact
    { toRingHom := IsLocalization.Away.lift (coordinateMatrix k n).det h
      commutes' r := by
        change (IsLocalization.Away.lift (S := GeneralLinearCoordinates k n)
          (coordinateMatrix k n).det h) (algebraMap k (GeneralLinearCoordinates k n) r) = _
        rw [IsScalarTower.algebraMap_apply k (MatrixCoordinates k n) (GeneralLinearCoordinates k n),
          IsLocalization.Away.lift_eq]
        exact f.commutes r }

/-- Localization's universal property identifies its algebra maps with GL. -/
private def coordinatePointsEquiv (k : CommRingCat.{u}) (n : ℕ)
    (A : Type u) [CommRing A] [Algebra k A] :
    (GeneralLinearCoordinates k n →ₐ[k] A) ≃ Matrix.GeneralLinearGroup (Fin n) A where
  toFun := coordinatePoint k n
  invFun := coordinateEvaluation k n
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (coordinateMatrix k n).det)
    apply MvPolynomial.algHom_ext
    intro ij
    change coordinateEvaluation k n (coordinatePoint k n f)
      (algebraMap (MatrixCoordinates k n) (GeneralLinearCoordinates k n) (MvPolynomial.X ij)) = _
    simp [coordinateEvaluation, coordinatePoint, Matrix.GeneralLinearGroup.mk'',
      Matrix.nonsingInvUnit, Matrix.invertibleOfIsUnitDet]
    rfl
  right_inv a := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp [coordinatePoint, coordinateEvaluation, Matrix.GeneralLinearGroup.mk'',
      Matrix.nonsingInvUnit, Matrix.invertibleOfIsUnitDet]


/-- Matrix-valued points with their actual pullback on global sections. -/
private def generalLinearFunctor (k : CommRingCat.{u}) (n : ℕ) :
    (Over (Spec k))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.unop.left.appTop.hom)
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    change Matrix.GeneralLinearGroup.map (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appTop.hom a = a
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    change Matrix.GeneralLinearGroup.map (g.unop.left ≫ f.unop.left).appTop.hom a = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      Matrix.GeneralLinearGroup.map_comp]
    rfl

/-- The Γ–Spec adjunction and localization construct the GL representation. -/
private def generalLinearRepresentation (k : CommRingCat.{u}) (n : ℕ) :
    (generalLinearFunctor k n ⋙ forget _).RepresentableBy
      (specOver (k := k) (GeneralLinearCoordinates k n)) where
  homEquiv {X} := by
    letI := globalSectionsAlgebra (k := k) X
    exact (specOverPointEquiv X (GeneralLinearCoordinates k n)).trans
      (coordinatePointsEquiv k n Γ(X.left, ⊤))
  homEquiv_comp {X X'} f a := by
    letI := globalSectionsAlgebra (k := k) X
    letI := globalSectionsAlgebra (k := k) X'
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (specOverPointEquiv _ (GeneralLinearCoordinates k n) (f ≫ a))
      (algebraMap (MatrixCoordinates k n) (GeneralLinearCoordinates k n) (MvPolynomial.X (i,j))) = _
    rw [specOverPointEquiv_precomp]
    rfl

/-- The general linear scheme over any base ring; its construction is the
spectrum of the matrix-coordinate polynomial ring localized at determinant. -/
def generalLinearScheme (k : CommRingCat.{u}) (n : ℕ) : Grp (Over (Spec k)) := by
  let X := specOver (k := k) (GeneralLinearCoordinates k n)
  letI := GrpObj.ofRepresentableBy X (generalLinearFunctor k n)
    (generalLinearRepresentation k n)
  exact ⟨X⟩

/-- Connection to the existing matrix group for every test scheme, through
its actual ring of global sections. The empty matrix is included. -/
def generalLinearSchemePoints (k : CommRingCat.{u}) (n : ℕ) (T : Over (Spec k)) :
    (T ⟶ (generalLinearScheme k n).X) ≃
      Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) :=
  (generalLinearRepresentation k n).homEquiv

/-- GL points commute with the actual pullback of global coefficients. -/
theorem generalLinearSchemePoints_natural (k : CommRingCat.{u}) (n : ℕ)
    {T U : Over (Spec k)} (f : U ⟶ T) (x : T ⟶ (generalLinearScheme k n).X) :
    generalLinearSchemePoints k n U (f ≫ x) =
      Matrix.GeneralLinearGroup.map f.left.appTop.hom (generalLinearSchemePoints k n T x) :=
  (generalLinearRepresentation k n).homEquiv_comp f x

/-- The GL representation respects its native group-scheme multiplication. -/
theorem generalLinearSchemePoints_mul (k : CommRingCat.{u}) (n : ℕ) (T : Over (Spec k))
    (x y : T ⟶ (generalLinearScheme k n).X) :
    generalLinearSchemePoints k n T
      (CategoryTheory.CartesianMonoidalCategory.lift x y ≫ MonObj.mul) =
        generalLinearSchemePoints k n T x * generalLinearSchemePoints k n T y := by
  exact ((yonedaGrpObjIsoOfRepresentableBy
    (specOver (k := k) (GeneralLinearCoordinates k n))
    (generalLinearFunctor k n) (generalLinearRepresentation k n)).hom.app (op T)).hom.map_mul x y

/-- Determinant localization of the finite polynomial algebra is smooth;
this statement permits arbitrary rings and rank zero. -/
theorem generalLinearScheme_smooth (k : CommRingCat.{u}) (n : ℕ) :
    Smooth (generalLinearScheme k n).X.hom := by
  haveI : Algebra.Smooth k (MatrixCoordinates k n) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth (MatrixCoordinates k n) (GeneralLinearCoordinates k n) :=
    Algebra.Smooth.of_isLocalization_Away (coordinateMatrix k n).det
  haveI : Algebra.Smooth k (GeneralLinearCoordinates k n) :=
    Algebra.Smooth.comp k (MatrixCoordinates k n) (GeneralLinearCoordinates k n)
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (GeneralLinearCoordinates k n))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap k (GeneralLinearCoordinates k n))
  rw [RingHom.smooth_algebraMap]
  infer_instance

/-- Determinant localization presents GL as an affine scheme over its base. -/
theorem generalLinearScheme_affine (k : CommRingCat.{u}) (n : ℕ) :
    IsAffineHom (generalLinearScheme k n).X.hom := by
  change IsAffineHom
    (Spec.map (CommRingCat.ofHom (algebraMap k (GeneralLinearCoordinates k n))))
  infer_instance

end
end SHIGURE.StackGeometry
