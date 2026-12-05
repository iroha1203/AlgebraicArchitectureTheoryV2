import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeSheaf

/-! # The canonical map from symmetric degrees into the actual algebra sheaf -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}}

/-- The actual sectionwise inclusion followed by the ring-sheafification unit. -/
def symmetricDegreePresheafInclusion (M : X.Modules) (n : ℕ) :
    symmetricDegreePresheaf M n ⟶ (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra M)).val where
  app U := ModuleCat.ofHom
    (X := (symmetricDegreePresheaf M n).obj U)
    (Y := (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra M)).val.obj U) {
    toFun x := ((toSheafify (Opens.grothendieckTopology X)
      (SymmetricAlgebraSheaf.presheaf M)).app U).hom x.val
    map_add' x y := map_add _ _ _
    map_smul' r x := by
      let η : CommRingCat.of (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) ⟶
          (SymmetricAlgebraSheaf.algebra M).right.val.obj U :=
        (toSheafify (Opens.grothendieckTopology X)
          (SymmetricAlgebraSheaf.presheaf M)).app U
      change η.hom
          (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r * x.val) =
        η.hom (algebraMap (X.presheaf.obj U)
          (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r) * η.hom x.val
      exact map_mul η.hom _ _ }
  naturality {U V} i := by
    ext x
    exact congrArg (fun f => f x.val)
      ((toSheafify (Opens.grothendieckTopology X)
        (SymmetricAlgebraSheaf.presheaf M)).naturality i)

/-- Extend the canonical degree map to the actual symmetric algebra module sheaf. -/
def symmetricDegreeInclusion (M : X.Modules) (n : ℕ) :
    symmetricDegreeSheaf M n ⟶ algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra M) :=
  (symmetricDegreeSheafHomEquiv M n _).symm (symmetricDegreePresheafInclusion M n)

/-- Universality recovers the original sectionwise map on the full degree presheaf. -/
theorem symmetricDegreeInclusion_restrict (M : X.Modules) (n : ℕ) :
    symmetricDegreeSheafHomEquiv M n _ (symmetricDegreeInclusion M n) =
      symmetricDegreePresheafInclusion M n :=
  (symmetricDegreeSheafHomEquiv M n _).apply_symm_apply _

end SHIGURE.PolynomialRealizations
