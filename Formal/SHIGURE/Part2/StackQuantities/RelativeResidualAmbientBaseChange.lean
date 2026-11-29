import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAmbientCoordinates
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAlgebraBaseChange

/-! # Actual scalar extension of ambient algebra sections

The ambient algebra's generated underlying module has its actual Cartesian
comparison on every test arrow. Its affine scalar-extension equivalence
and original ring-unit map construct the algebra comparison without charts
or flatness assumptions.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualAmbientCoordinates
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualGeometry
open scoped TensorProduct
universe u
variable {F : StackGeometry.SchemePF.{u}} (C : QuasiCoherentAlgebraOnStack F)
    (hF : ∀ X, IsGroupoid (StackGeometry.Fiber F X))

/-- Original ambient module sections have the actual full scalar-extension
comparison on arbitrary test arrows over the groupoid-valued base. -/
def ambientModuleSectionsEquiv {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    let A := (C.algebra T).algebraSheaf
    let B := (C.algebra T').algebraSheaf
    letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (Γ(T'.base,V.1) ⊗[Γ(T.base,U.1)] A.right.val.obj (op U.1)) ≃ₗ[Γ(T'.base,V.1)]
      B.right.val.obj (op V.1) := by
  letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  haveI := algebraModuleOnStack_isCartesian C hF f
  exact SymmetricAlgebraAffinePullback.moduleSectionsEquiv f.base
    ((algebraModuleOnStack C).module T) (algebraModuleOnStack_quasiCoherent C T)
    (asIso ((algebraModuleOnStack C).transition f)) U V inside

/-- The module scalar-extension comparison retains the actual coordinate ring map on unit tensors. -/
theorem ambientModuleSectionsEquiv_unit {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (x : (C.algebra T).algebraSheaf.right.val.obj (op U.1)) :
    let A := (C.algebra T).algebraSheaf
    let B := (C.algebra T').algebraSheaf
    letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    ambientModuleSectionsEquiv C hF f U V inside (1 ⊗ₜ[Γ(T.base,U.1)] x) =
      coordinateRingHom C f U V inside x := by
  letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  haveI := algebraModuleOnStack_isCartesian C hF f
  exact (SymmetricAlgebraAffinePullback.moduleSectionsEquiv_unit f.base
    ((algebraModuleOnStack C).module T) (algebraModuleOnStack_quasiCoherent C T)
    (asIso ((algebraModuleOnStack C).transition f)) U V inside x).trans
      (coordinateRingHom_module_unit C f U V inside x)

/-- The actual ambient scalar-extension algebra isomorphism is built
from the original module comparison and its actual coordinate unit. -/
def ambientSectionsAlgEquiv {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    let A := (C.algebra T).algebraSheaf
    let B := (C.algebra T').algebraSheaf
    letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (Γ(T'.base,V.1) ⊗[Γ(T.base,U.1)] A.right.val.obj (op U.1)) ≃ₐ[Γ(T'.base,V.1)]
      B.right.val.obj (op V.1) := by
  let A := (C.algebra T).algebraSheaf
  let B := (C.algebra T').algebraSheaf
  letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
  exact baseChangeAlgEquivOfLinear Γ(T'.base,V.1) (coordinateRingHom C f U V inside)
    (coordinateRingHom_scalar C f U V inside) (ambientModuleSectionsEquiv C hF f U V inside)
    (ambientModuleSectionsEquiv_unit C hF f U V inside)

/-- The constructed ambient algebra comparison has the original
coordinate restriction as its right-unit ring map. -/
theorem ambientSectionsAlgEquiv_unit {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    let A := (C.algebra T).algebraSheaf
    let B := (C.algebra T').algebraSheaf
    letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (ambientSectionsAlgEquiv C hF f U V inside).toRingHom.comp
      (Algebra.TensorProduct.includeRight : A.right.val.obj (op U.1) →ₐ[Γ(T.base,U.1)]
        Γ(T'.base,V.1) ⊗[Γ(T.base,U.1)] A.right.val.obj (op U.1)).toRingHom =
      coordinateRingHom C f U V inside := by
  let A := (C.algebra T).algebraSheaf
  let B := (C.algebra T').algebraSheaf
  letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
  exact baseChangeAlgEquivOfLinear_unit Γ(T'.base,V.1) (coordinateRingHom C f U V inside)
    (coordinateRingHom_scalar C f U V inside) (ambientModuleSectionsEquiv C hF f U V inside)
    (ambientModuleSectionsEquiv_unit C hF f U V inside)

end SHIGURE.StackQuantities.ResidualAmbientCoordinates
