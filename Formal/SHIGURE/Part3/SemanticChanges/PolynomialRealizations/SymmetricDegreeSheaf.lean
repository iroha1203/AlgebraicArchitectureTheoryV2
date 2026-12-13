import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeSemilinear
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! # Actual finite symmetric degrees as module sheaves

The degree presheaf uses the real structure ring and module on each open.
Module sheafification supplies a sheaf, rather than a symmetric power of
global sections. Its restriction is the existing symmetric-algebra map.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}}

/-- The intrinsic degree submodules on the original opens, before sheafification. -/
def symmetricDegreePresheaf (M : X.Modules) (n : ℕ) : X.PresheafOfModules where
  obj U := ModuleCat.of (X.presheaf.obj U)
    (intrinsicDegreePiece (X.presheaf.obj U) (M.val.obj U) n)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of (X.presheaf.obj U)
      (intrinsicDegreePiece (X.presheaf.obj U) (M.val.obj U) n))
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.val.map i).hom).obj
      (ModuleCat.of (X.presheaf.obj V)
        (intrinsicDegreePiece (X.presheaf.obj V) (M.val.obj V) n))) {
    toFun := degreePieceSemilinearMap (X.presheaf.map i).hom
      { toFun := M.val.map i
        map_add' := map_add _
        map_smul' := M.val.map_smul i } n
    map_add' := map_add _
    map_smul' := fun r x =>
      (degreePieceSemilinearMap (X.presheaf.map i).hom
        { toFun := M.val.map i
          map_add' := map_add _
          map_smul' := M.val.map_smul i } n).map_smulₛₗ r x }
  map_id U := by
    ext x
    apply Subtype.ext
    change (SymmetricAlgebraSheaf.presheaf M).map (𝟙 U) x.val = x.val
    rw [(SymmetricAlgebraSheaf.presheaf M).map_id]
    rfl
  map_comp {U V W} i j := by
    ext x
    apply Subtype.ext
    change (SymmetricAlgebraSheaf.presheaf M).map (i ≫ j) x.val =
      (SymmetricAlgebraSheaf.presheaf M).map j
        ((SymmetricAlgebraSheaf.presheaf M).map i x.val)
    rw [(SymmetricAlgebraSheaf.presheaf M).map_comp]
    rfl

/-- Sheafify over the identity of the structure ring to keep the degree coefficients of Proposition
7.9(3) on the same scheme. -/
private def sheafifyModulePresheaf (P : X.PresheafOfModules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P

/-- Use the module sheafification adjunction to extend compatible degree maps into a given sheaf in
Proposition 7.9(3). -/
private def moduleSheafificationHomEquiv (P : X.PresheafOfModules) (N : X.Modules) :
    (sheafifyModulePresheaf P ⟶ N) ≃ (P ⟶ N.val) :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)

/-- Transpose the identity of the sheafification to insert local degree elements into the sheaf of
Proposition 7.9(3). -/
private def moduleSheafificationUnit (P : X.PresheafOfModules) :
    P ⟶ (sheafifyModulePresheaf P).val :=
  moduleSheafificationHomEquiv P (sheafifyModulePresheaf P) (𝟙 _)

/-- Sheafify the actual degree presheaf in modules over the same structure sheaf. -/
def symmetricDegreeSheaf (M : X.Modules) (n : ℕ) : X.Modules :=
  sheafifyModulePresheaf (symmetricDegreePresheaf M n)

/-- The canonical map from a sectionwise intrinsic degree into its module sheafification. -/
def symmetricDegreeSheafUnit (M : X.Modules) (n : ℕ) :
    symmetricDegreePresheaf M n ⟶ (symmetricDegreeSheaf M n).val :=
  moduleSheafificationUnit (symmetricDegreePresheaf M n)

/-- Extend an actual compatible family of linear degree maps uniquely to a module sheaf. -/
def symmetricDegreeSheafHomEquiv (M : X.Modules) (n : ℕ) (N : X.Modules) :
    (symmetricDegreeSheaf M n ⟶ N) ≃ (symmetricDegreePresheaf M n ⟶ N.val) :=
  moduleSheafificationHomEquiv (symmetricDegreePresheaf M n) N

/-- An actual product of module sections supplies a section of the sheafified degree. -/
def symmetricDegreePure (M : X.Modules) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) : (symmetricDegreeSheaf M n).val.obj U :=
  (symmetricDegreeSheafUnit M n).app U
    ⟨∏ i, SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) (x i),
      ⟨SymmetricPower.tprod _ x, symPowerToAlgebra_tprod _ _ n x⟩⟩

end SHIGURE.PolynomialRealizations
