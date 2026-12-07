import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearMatrixChanges
import Mathlib.AlgebraicGeometry.Cover.Open

/-! # Primitive coefficient equations detected by the affine cover -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges MvPolynomial

/-- Every coefficient in the actual structure sheaf is determined by its
restrictions to the scheme's affine cover, also for an empty scheme. -/
theorem globalCoefficient_eq_of_affineCover {X : Scheme.{u}} {a b : Γ(X, ⊤)}
    (eq : ∀ j : X.affineCover.I₀, (X.affineCover.f j).appTop a = (X.affineCover.f j).appTop b) :
    a = b :=
  Scheme.OpenCover.ext_elem a b X.affineOpenCover.openCover (by
    intro j
    exact eq j)

/-- Both original translated primitive residuals are reflected by the
actual affine restrictions after an injective map into global sections. -/
theorem linearPreservesAll_of_affineCover {R : Type u} [CommRing R] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (i : Interpretation S T) (A : NaturalModel R S m) (B : NaturalModel R T n)
    (M : StateMatrices R i.onSort m n) {X : Scheme.{u}}
    (c : R →+* Γ(X, ⊤)) (injective : Function.Injective c)
    (localPreserves : ∀ j : X.affineCover.I₀,
      let g := (X.affineCover.f j).appTop.hom.comp c
      LinearPreservesAll i (A.baseChange g) (B.baseChange g) (M.map g).toNatural) :
    LinearPreservesAll i A B M.toNatural := by
  apply (linearPreservesAll_iff_coeff_zero i A B M).2
  constructor
  · intro f o d
    apply injective
    apply globalCoefficient_eq_of_affineCover
    intro j
    let g := (X.affineCover.f j).appTop.hom.comp c
    have h := (linearPreservesAll_iff_coeff_zero i (A.baseChange g) (B.baseChange g) (M.map g)).1
      (localPreserves j)
    change g (coeff d (totalLinearResidual i A B M f o)) = g 0
    exact (totalLinearResidual_coeff_baseChange i A B M g f o d).symm.trans
      ((h.1 f o d).trans (map_zero g).symm)
  · intro q o d
    apply injective
    apply globalCoefficient_eq_of_affineCover
    intro j
    let g := (X.affineCover.f j).appTop.hom.comp c
    have h := (linearPreservesAll_iff_coeff_zero i (A.baseChange g) (B.baseChange g) (M.map g)).1
      (localPreserves j)
    change g (coeff d (quantityLinearResidual i A B M q o)) = g 0
    exact (quantityLinearResidual_coeff_baseChange i A B M g q o d).symm.trans
      ((h.2 q o d).trans (map_zero g).symm)

end SHIGURE.ConstrainedChanges
