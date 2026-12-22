import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafNaturalMaps
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Extension of module sections over a test of an affine scheme

## Implementation notes

For an arbitrary test over Spec R the relative adjunction gives the
algebra of global sections. The original tilde unit, followed by the
pullback unit, gives a semilinear map from the module into the sections
of its pulled-back sheaf. We extend it to a linear map on the actual
tensor product. The formula is independent of any finiteness property.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N P : ModuleCat.{u} R} {X Y : Scheme.{u}}

/-- The algebra of global functions of the original test over the affine base. -/
def testAlgebra (g : X ⟶ Spec (.of R)) : CommAlgCat.{u} R :=
  letI : Algebra R Γ(X, ⊤) := globalSectionsAlgebra (Over.mk g)
  CommAlgCat.of R Γ(X, ⊤)

/-- The structural coefficient map is pullback of the canonical functions on the spectrum. -/
theorem testAlgebra_map (g : X ⟶ Spec (.of R)) (r : R) :
    algebraMap R (testAlgebra g) r = g.appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
  have e : specGlobalHom g = (Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Γ.map g.op := by
    change ((ΓSpec.adjunction.homEquiv X (op (.of R))).symm g).unop = _
    rw [Adjunction.homEquiv_counit, ΓSpec.adjunction_counit_app]
    rfl
  exact congrArg (fun a : CommRingCat.of R ⟶ Γ(X, ⊤) => a r) e

/-- The carrier sheaf associated to the given coefficient module. -/
abbrev sheaf (M : ModuleCat.{u} R) : (Spec (.of R)).Modules :=
  (tilde.functor (.of R)).obj M

/-- Actual global sections of the pulled carrier on a general scheme test. -/
abbrev Sections (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R) :=
  ((Scheme.Modules.pullback g).obj (sheaf M)).val.obj (op ⊤)

/-- Sections use scalar multiplication by the global functions of the test. -/
instance sectionModule (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R) :
    Module (testAlgebra g) (Sections g M) :=
  inferInstanceAs (Module Γ(X, ⊤) (Sections g M))

/-- The adjunction unit as a semilinear map on the top open. -/
def pullUnit (g : Y ⟶ X) (E : X.Modules) :
    E.val.obj (op ⊤) →ₛₗ[g.appTop.hom]
      ((Scheme.Modules.pullback g).obj E).val.obj (op ⊤) where
  toFun x := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E).val.app (op ⊤) x
  map_add' x y :=
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E).val.app (op ⊤)).hom.map_add x y
  map_smul' r x :=
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E).val.app (op ⊤)).hom.map_smul r x

/-- The actual section on Spec R coming from an element of the original module. -/
def baseSection (M : ModuleCat.{u} R) (m : M) : (sheaf M).val.obj (op ⊤) :=
  ((tilde.adjunction (R := .of R)).unit.app M) m

/-- The tilde unit respects addition. -/
theorem baseSection_add (m n : M) : baseSection M (m + n) = baseSection M m + baseSection M n :=
  (((tilde.adjunction (R := .of R)).unit.app M).hom.map_add m n)

/-- The tilde unit uses precisely the usual map from the ring to its functions. -/
theorem baseSection_smul (r : R) (m : M) :
    baseSection M (r • m) = (Scheme.ΓSpecIso (.of R)).inv r • baseSection M m :=
  (((tilde.adjunction (R := .of R)).unit.app M).hom.map_smul r m)

/-- Naturality of the associated-sheaf section in the original module map. -/
theorem baseSection_map (k : M ⟶ N) (m : M) :
    ((tilde.functor (.of R)).map k).val.app (op ⊤) (baseSection M m) = baseSection N (k m) :=
  congrArg (fun a => a m) ((tilde.adjunction (R := .of R)).unit.naturality k).symm

/-- The section on the arbitrary test determined by one original module element. -/
def testSection (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R) (m : M) : Sections g M :=
  pullUnit g (sheaf M) (baseSection M m)

/-- The original generator is transported semilinearly along the relative structure map. -/
theorem testSection_smul (g : X ⟶ Spec (.of R)) (r : R) (m : M) :
    testSection g M (r • m) = algebraMap R (testAlgebra g) r • testSection g M m := by
  rw [testSection, baseSection_smul, LinearMap.map_smulₛₗ, testAlgebra_map]
  rfl

/-- The linear extension into global sections, before imposing any module assumptions. -/
def sectionMap (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R) :
    testAlgebra g ⊗[R] M →ₗ[testAlgebra g] Sections g M := by
  letI : Module R (Sections g M) := Module.compHom _ (algebraMap R (testAlgebra g))
  letI : IsScalarTower R (testAlgebra g) (Sections g M) :=
    IsScalarTower.of_compHom R (testAlgebra g) _
  let a : M →ₗ[R] Sections g M :=
    { toFun := testSection g M
      map_add' m n := by simp only [testSection, baseSection_add, map_add]
      map_smul' r m := testSection_smul g r m }
  exact a.liftBaseChange (testAlgebra g)

/-- A pure tensor gives the scalar multiple of the section supplied by the two units. -/
theorem sectionMap_tmul (g : X ⟶ Spec (.of R)) (s : testAlgebra g) (m : M) :
    sectionMap g M (s ⊗ₜ[R] m) = s • testSection g M m := rfl

/-- Action of the original module comparison on these sections. -/
def sectionAction (g : X ⟶ Spec (.of R)) (k : M ⟶ N) :
    Sections g M →ₗ[testAlgebra g] Sections g N :=
  (((Scheme.Modules.pullback g).map ((tilde.functor (.of R)).map k)).val.app (op ⊤)).hom

/-- Actual identity maps act identically on every original section. -/
theorem sectionAction_id (g : X ⟶ Spec (.of R)) (x : Sections g M) :
    sectionAction g (𝟙 M) x = x := by
  rw [sectionAction, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Section action respects arbitrary composites of module comparisons. -/
theorem sectionAction_comp (g : X ⟶ Spec (.of R)) (k : M ⟶ N) (l : N ⟶ P)
    (x : Sections g M) :
    sectionAction g (k ≫ l) x = sectionAction g l (sectionAction g k x) := by
  rw [sectionAction, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Section action is additive in the map on every test, including nonaffine tests. -/
def sectionActionAdd (g : X ⟶ Spec (.of R)) (x : Sections g M) (N : ModuleCat.{u} R) :
    (M ⟶ N) →+ Sections g N := by
  letI : (tilde.functor (.of R)).Additive :=
    { map_add := by intro A B f h; exact tilde.map_add f h }
  exact
    { toFun := fun k => sectionAction g k x
      map_zero' := by
        rw [sectionAction, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]
        rfl
      map_add' := by
        intro k l
        rw [sectionAction, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]
        rfl }

/-- Naturality in a module comparison on sections arising from the base. -/
theorem testSection_map (g : X ⟶ Spec (.of R)) (k : M ⟶ N) (m : M) :
    sectionAction g k (testSection g M m) = testSection g N (k m) := by
  rw [testSection, testSection, ← baseSection_map k]
  exact congrArg (fun a => a.val.app (op ⊤) (baseSection M m))
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality
      ((tilde.functor (.of R)).map k)).symm

/-- The actual module comparison on pulled sections equals its scalar extension
at every tensor input. This applies without any flatness assumption. -/
theorem sectionMap_map (g : X ⟶ Spec (.of R)) (k : M ⟶ N) (x : testAlgebra g ⊗[R] M) :
    sectionAction g k (sectionMap g M x) = sectionMap g N (k.hom.baseChange (testAlgebra g) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m => rw [LinearMap.baseChange_tmul, sectionMap_tmul, sectionMap_tmul,
      map_smul, testSection_map]

end

end SHIGURE.Reconstruction.ProjectiveTests
