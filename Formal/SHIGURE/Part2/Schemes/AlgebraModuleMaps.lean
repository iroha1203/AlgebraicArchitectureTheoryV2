import Formal.SHIGURE.Part2.Schemes.AlgebraModule
import Formal.SHIGURE.Part2.Schemes.RelativeSpecSheaves

/-! # Underlying module maps of actual sheaf-algebra transitions

The map on modules retains the original local ring maps and uses their
square with the structure sheaves to obtain scalar linearity. It is the
direct-image map whose adjoint supplies Cartesian module transitions.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- An actual map of algebra sheaves over a scheme morphism is a map
of the underlying modules into direct image. Linearity follows from its
original square with the structure sheaves. -/
def algebraUnderlyingDirectImageMap {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {C : Under Y.sheaf}
    (g : A ⟶ (pushforwardAlgebra f).obj C) :
    algebraUnderlyingModule A ⟶
      (Scheme.Modules.pushforward f).obj (algebraUnderlyingModule C) where
  val := {
    app U := ModuleCat.ofHom
      (X := (algebraUnderlyingModule A).val.obj U)
      (Y := ((Scheme.Modules.pushforward f).obj (algebraUnderlyingModule C)).val.obj U) {
      toFun := (g.right.val.app U).hom
      map_add' := map_add (g.right.val.app U).hom
      map_smul' := by
        intro r x
        let r' : X.presheaf.obj U := r
        let x' : A.right.val.obj U := x
        let gU : A.right.val.obj U ⟶ C.right.val.obj (op (f ⁻¹ᵁ U.unop)) := g.right.val.app U
        let aU : X.presheaf.obj U ⟶ A.right.val.obj U := A.hom.val.app U
        let cU : Y.presheaf.obj (op (f ⁻¹ᵁ U.unop)) ⟶
          C.right.val.obj (op (f ⁻¹ᵁ U.unop)) := C.hom.val.app (op (f ⁻¹ᵁ U.unop))
        change gU.hom (aU.hom r' * x') = cU.hom (f.app U.unop r') * gU.hom x'
        rw [map_mul]
        have square := congrArg (fun h => (h.val.app U).hom r') g.w
        exact congrArg (fun y => y * gU.hom x') square.symm }
    naturality {U V} i := by
      ext x
      exact congrArg (fun h => h x) (g.right.val.naturality i) }

/-- Evaluation normal form: the module transition is the original
ring map on sections. This simp direction removes only the module wrapper. -/
@[simp] theorem algebraUnderlyingDirectImageMap_app {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {C : Under Y.sheaf}
    (g : A ⟶ (pushforwardAlgebra f).obj C) (U : X.Opens)
    (x : A.right.val.obj (op U)) :
    (algebraUnderlyingDirectImageMap f g).val.app (op U) x =
      (g.right.val.app (op U)).hom x := rfl

/-- Forgetting algebra multiplication preserves each actual map of local
sections. The algebra square supplies exactly its scalar linearity. -/
def algebraUnderlyingFunctor (X : Scheme.{u}) : Under X.sheaf ⥤ X.Modules where
  obj := algebraUnderlyingModule
  map g := algebraUnderlyingDirectImageMap (𝟙 X) g
  map_id A := by
    ext U x
    rfl
  map_comp g h := by
    ext U x
    rfl

/-- Direct image commutes with forgetting algebra multiplication. Both
module structures act through the same composite map of structure rings. -/
def underlyingDirectImageIso {X Y : Scheme.{u}} (f : Y ⟶ X) (C : Under Y.sheaf) :
    algebraUnderlyingModule ((pushforwardAlgebra f).obj C) ≅
      (Scheme.Modules.pushforward f).obj (algebraUnderlyingModule C) :=
  Iso.refl _

/-- Direct-image comparison natural in the original sheaf algebra;
all components retain the same section maps. -/
def underlyingDirectImageNatIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pushforwardAlgebra f ⋙ algebraUnderlyingFunctor X ≅
      algebraUnderlyingFunctor Y ⋙ Scheme.Modules.pushforward f :=
  NatIso.ofComponents (underlyingDirectImageIso f) (by
    intro A C g
    ext U x
    rfl)

/-- Evaluation normal form for the underlying-module functor: expose
the original local ring map without changing its source sections. -/
@[simp] theorem algebraUnderlyingFunctor_map_app {X : Scheme.{u}}
    {A C : Under X.sheaf} (g : A ⟶ C) (U : X.Opens)
    (x : A.right.val.obj (op U)) :
    ((algebraUnderlyingFunctor X).map g).val.app (op U) x =
      (g.right.val.app (op U)).hom x := rfl

/-- Evaluation normal form of direct image: the comparison is identity
on the actual sections of the original algebra sheaf. -/
@[simp] theorem underlyingDirectImageIso_hom_app {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under Y.sheaf) (U : X.Opens)
    (x : C.right.val.obj (op (f ⁻¹ᵁ U))) :
    (underlyingDirectImageIso f C).hom.val.app (op U) x = x := rfl

/-- Evaluation normal form of inverse direct image: the comparison is
identity on the same local sections. -/
@[simp] theorem underlyingDirectImageIso_inv_app {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under Y.sheaf) (U : X.Opens)
    (x : C.right.val.obj (op (f ⁻¹ᵁ U))) :
    (underlyingDirectImageIso f C).inv.val.app (op U) x = x := rfl

end SHIGURE.SchemeDescent
