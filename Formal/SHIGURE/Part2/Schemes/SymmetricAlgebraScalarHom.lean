import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf
import Formal.SHIGURE.Part2.Schemes.ModuleTensor

/-! # Scalar-valued maps from the actual symmetric algebra sheaf

The identity structure algebra has the original structure module as its
underlying module. Its standard comparison turns the symmetric algebra
universal property into a scalar-valued Hom equivalence, retaining the
actual action on every pure module generator.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite
universe u

/-- The identity structure algebra has the original unit module, with identity section functions. -/
def unitAlgebraUnderlyingIso (X : Scheme.{u}) :
    algebraUnderlyingModule (Under.mk (𝟙 X.sheaf)) ≅ unitModule X where
  hom :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (algebraUnderlyingModule (Under.mk (𝟙 X.sheaf))).val.obj U)
          (Y := (unitModule X).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  inv :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (unitModule X).val.obj U)
          (Y := (algebraUnderlyingModule (Under.mk (𝟙 X.sheaf))).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

/-- The forward unit comparison retains each original structure section. -/
@[simp] theorem unitAlgebraUnderlyingIso_hom_apply (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (x : (algebraUnderlyingModule (Under.mk (𝟙 X.sheaf))).val.obj U) :
    (unitAlgebraUnderlyingIso X).hom.val.app U x = x := rfl

/-- The inverse unit comparison retains each original structure section. -/
@[simp] theorem unitAlgebraUnderlyingIso_inv_apply (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (x : (unitModule X).val.obj U) :
    (unitAlgebraUnderlyingIso X).inv.val.app U x = x := rfl

namespace SymmetricAlgebraSheaf
variable {X : Scheme.{u}}

/-- Actual algebra maps to the structure algebra correspond to native scalar-valued module maps. -/
def scalarHomEquiv (E : X.Modules) :
    (algebra E ⟶ Under.mk (𝟙 X.sheaf)) ≃ (E ⟶ unitModule X) :=
  (homEquiv E (Under.mk (𝟙 X.sheaf))).trans (unitAlgebraUnderlyingIso X).homToEquiv

/-- A native scalar-valued module map extends to an actual structure-algebra map. -/
def scalarLift (E : X.Modules) (f : E ⟶ unitModule X) :
    algebra E ⟶ Under.mk (𝟙 X.sheaf) :=
  lift E (Under.mk (𝟙 X.sheaf)) (f ≫ (unitAlgebraUnderlyingIso X).inv)

/-- The inverse scalar Hom equivalence is the original symmetric algebra extension. -/
theorem scalarHomEquiv_symm_apply (E : X.Modules) (f : E ⟶ unitModule X) :
    (scalarHomEquiv E).symm f = scalarLift E f := rfl

/-- Restriction through the scalar Hom equivalence reads the original pure generator on every open. -/
theorem scalarHomEquiv_apply (E : X.Modules) (g : algebra E ⟶ Under.mk (𝟙 X.sheaf))
    (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    ((scalarHomEquiv E) g).val.app U m = g.right.val.app U ((ι E).val.app U m) := rfl

/-- Extending and then restricting scalar maps recovers the original native module map. -/
@[simp] theorem scalarHomEquiv_scalarLift (E : X.Modules) (f : E ⟶ unitModule X) :
    scalarHomEquiv E (scalarLift E f) = f := (scalarHomEquiv E).apply_symm_apply f

/-- A scalar extension evaluates each original sheaf generator by its specified native module map. -/
@[simp] theorem scalarLift_ι_apply (E : X.Modules) (f : E ⟶ unitModule X)
    (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    (scalarLift E f).right.val.app U ((ι E).val.app U m) = f.val.app U m := by
  rw [scalarLift, ι_apply, lift_ι_apply]
  rfl

/-- Scalar extension is natural under precomposition with any original module-sheaf map. -/
theorem scalarLift_precompose {E N : X.Modules} (f : E ⟶ N) (g : N ⟶ unitModule X) :
    map f ≫ scalarLift N g = scalarLift E (f ≫ g) := by
  apply hom_ext
  intro U m
  change (scalarLift N g).right.val.app U ((map f).right.val.app U ((ι E).val.app U m)) = _
  rw [map_ι_apply, scalarLift_ι_apply, scalarLift_ι_apply]
  rfl

/-- The scalar Hom equivalence respects the actual symmetric map of an original module morphism. -/
theorem scalarHomEquiv_precompose {E N : X.Modules} (f : E ⟶ N)
    (g : algebra N ⟶ Under.mk (𝟙 X.sheaf)) :
    scalarHomEquiv E (map f ≫ g) = f ≫ scalarHomEquiv N g := by
  apply SheafOfModules.hom_ext
  ext U m
  rw [scalarHomEquiv_apply]
  change g.right.val.app U ((map f).right.val.app U ((ι E).val.app U m)) = _
  rw [map_ι_apply]
  exact (scalarHomEquiv_apply N g U (f.val.app U m)).symm

end SymmetricAlgebraSheaf

end SHIGURE.SchemeDescent
