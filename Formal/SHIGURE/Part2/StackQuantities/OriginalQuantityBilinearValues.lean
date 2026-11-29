import Formal.SHIGURE.Part2.Schemes.ModuleTensor

/-! # Original bilinear values on scheme modules

The tensor row of Definition 6.9 consists of bilinear operations on original
local sections, commuting with restriction. This file connects that independent
data to the existing sheafified tensor product. No quotient or tensor-module
Hom is used in the definition of the value data.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct

universe u

variable {T : Scheme.{u}} (M N K : T.Modules)

/-- Original bilinear quantities on local sections. The compatibility is
with the actual semilinear restriction maps of the original sheaves. -/
structure BilinearSectionValues where
  value (U : T.Opensᵒᵖ) : M.val.obj U →ₗ[T.presheaf.obj U] N.val.obj U →ₗ[T.presheaf.obj U] K.val.obj U
  naturality {U V : T.Opensᵒᵖ} (f : U ⟶ V) (x : M.val.obj U) (y : N.val.obj U) :
    K.val.map f (value U x y) = value V (M.val.map f x) (N.val.map f y)

/-- Bilinear values are determined by their values on every pair of local
sections; proof fields introduce no further data. -/
@[ext]
theorem BilinearSectionValues.ext {v w : BilinearSectionValues M N K}
    (h : ∀ U x y, v.value U x y = w.value U x y) : v = w := by
  cases v with | mk v hv =>
    cases w with | mk w hw =>
      have e : v = w := by funext U; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact h U x y
      subst e
      rfl

/-- The sectionwise tensor universal property identifies natural linear
maps from the tensor presheaf with the original bilinear section values. -/
def tensorPresheafOriginalValuesEquiv :
    (tensorPresheaf M N ⟶ K.val) ≃ BilinearSectionValues M N K where
  toFun f :=
    { value U := (TensorProduct.lift.equiv (RingHom.id (T.presheaf.obj U)) _ _ _).symm (f.app U).hom
      naturality := by
        intro U V i x y
        have e := PresheafOfModules.naturality_apply f i (x ⊗ₜ y)
        simpa only [TensorProduct.lift.equiv_symm_apply,
          PresheafOfModules.Monoidal.tensorObj_map_tmul] using e.symm }
  invFun v :=
    { app U := ModuleCat.ofHom (TensorProduct.lift (v.value U))
      naturality := by
        intro U V i
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.ofHom_hom,
          TensorProduct.lift.tmul, PresheafOfModules.Monoidal.tensorObj_map_tmul]
          using (v.naturality i x y).symm }
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    rfl
  right_inv v := by
    apply BilinearSectionValues.ext
    intro U x y
    rfl

/-- Definition 6.9, tensor row on an arbitrary scheme: morphisms from the
actual tensor sheaf are precisely original local bilinear quantities. -/
def tensorModuleOriginalValuesEquiv :
    (tensorModule M N ⟶ K) ≃ BilinearSectionValues M N K :=
  (tensorModuleHomEquiv M N K).trans (tensorPresheafOriginalValuesEquiv M N K)

end SHIGURE.StackQuantities
