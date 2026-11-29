import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAmbientBaseChange
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualImageBaseChange

/-! # Base change of full-source affine image ideals

The source stays the original pulled module. Actual source and ambient
section comparisons, together with the original inclusion square, give
the ordinary tensor-range theorem its genuine inputs on arbitrary tests.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualAmbientCoordinates
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualGeometry
open scoped TensorProduct
universe u

/-- The actual module-pullback unit turns the original inclusion
naturality square into its affine section equation. -/
private theorem module_unit_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M A : X.Modules} {N B : Y.Modules}
    (s : (Scheme.Modules.pullback f).obj M ⟶ N)
    (a : (Scheme.Modules.pullback f).obj A ⟶ B) (i : M ⟶ A) (j : N ⟶ B)
    (square : (Scheme.Modules.pullback f).map i ≫ a = s ≫ j)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    a.val.app (op V.1) (affinePullbackSectionsMap f A U V inside (i.val.app (op U.1) x)) =
      j.val.app (op V.1) (s.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) := by
  have h := congrArg (fun m : (Scheme.Modules.pullback f).obj M ⟶ B =>
    m.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) square
  change a.val.app (op V.1)
      (((Scheme.Modules.pullback f).map i).val.app (op V.1)
        (affinePullbackSectionsMap f M U V inside x)) = _ at h
  rewrite [affinePullbackSectionsMap_naturality] at h
  exact h

variable {F : StackGeometry.SchemePF.{u}} (C : QuasiCoherentAlgebraOnStack F)
    (hF : ∀ X, IsGroupoid (StackGeometry.Fiber F X))
include hF

/-- Genuine full-source pullback and inclusion comparisons carry its
actual affine image ideal along the actual coordinate ring map. -/
theorem sourceImage_baseChange {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (M : T.base.Modules) (N : T'.base.Modules) (qcM : IsQuasiCoherentModule M)
    (τ : (Scheme.Modules.pullback f.base).obj M ≅ N)
    (i : M ⟶ algebraUnderlyingModule (C.algebra T).algebraSheaf)
    (j : N ⟶ algebraUnderlyingModule (C.algebra T').algebraSheaf)
    (square : (Scheme.Modules.pullback f.base).map i ≫ (algebraModuleOnStack C).transition f = τ.hom ≫ j)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (I : Ideal ((C.algebra T).algebraSheaf.right.val.obj (op U.1)))
    (J : Ideal ((C.algebra T').algebraSheaf.right.val.obj (op V.1))) :
    let A := (C.algebra T).algebraSheaf
    let B := (C.algebra T').algebraSheaf
    letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (i.val.app (op U.1)).hom.range = I.restrictScalars Γ(T.base,U.1) →
    (j.val.app (op V.1)).hom.range = J.restrictScalars Γ(T'.base,V.1) →
    I.map (coordinateRingHom C f U V inside) = J := by
  let A := (C.algebra T).algebraSheaf
  let B := (C.algebra T').algebraSheaf
  letI : Algebra Γ(T.base,U.1) Γ(T'.base,V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T'.base,V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
  dsimp only
  intro image image'
  let source := SymmetricAlgebraAffinePullback.moduleSectionsEquiv f.base M qcM τ U V inside
  let ambient := ambientSectionsAlgEquiv C hF f U V inside
  apply fullSource_imageIdeal_baseChange (R := Γ(T.base,U.1))
    (A := A.right.val.obj (op U.1)) (B := B.right.val.obj (op V.1)) Γ(T'.base,V.1) (i.val.app (op U.1)).hom
    (j.val.app (op V.1)).hom I J image image' source ambient
    (coordinateRingHom C f U V inside) (ambientSectionsAlgEquiv_unit C hF f U V inside)
  intro x
  have unit : ambient (1 ⊗ₜ[Γ(T.base,U.1)] i.val.app (op U.1) x) =
      coordinateRingHom C f U V inside (i.val.app (op U.1) x) :=
    congrArg (fun r => r (i.val.app (op U.1) x)) (ambientSectionsAlgEquiv_unit C hF f U V inside)
  calc
    _ = coordinateRingHom C f U V inside (i.val.app (op U.1) x) := unit
    _ = ((algebraModuleOnStack C).transition f).val.app (op V.1)
        (affinePullbackSectionsMap f.base ((algebraModuleOnStack C).module T) U V inside
          (i.val.app (op U.1) x)) := (coordinateRingHom_module_unit C f U V inside _).symm
    _ = j.val.app (op V.1) (τ.hom.val.app (op V.1)
        (affinePullbackSectionsMap f.base M U V inside x)) :=
      module_unit_square f.base τ.hom ((algebraModuleOnStack C).transition f) i j square U V inside x
    _ = _ := congrArg (j.val.app (op V.1))
      (SymmetricAlgebraAffinePullback.moduleSectionsEquiv_unit f.base M qcM τ U V inside x).symm

end SHIGURE.StackQuantities.ResidualAmbientCoordinates
