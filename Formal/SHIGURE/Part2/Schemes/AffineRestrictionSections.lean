import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections

/-! # Actual affine restriction of quasi-coherent module sections -/
noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
universe u

/-- Applying the canonical identity-pullback comparison to the adjunction unit recovers the
original section on each open. -/
private theorem pullbackId_unit_apply {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (x : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M).val.app (op U) x) = x := by
  have h := pullbackId_homEquiv M
  rw [Adjunction.homEquiv_unit] at h
  have hx := congrArg (fun m => m.val.app (op U) x) h
  exact hx

/-- Affine restriction is scalar extension along the original restriction
of section rings, with its target the original sheaf section module. -/
def affineRestrictionSectionsEquiv {X : Scheme.{u}} (M : X.Modules)
    (qc : IsQuasiCoherentModule M) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (Γ(X, V.1) ⊗[Γ(X, U.1)] M.val.obj (op U.1)) ≃ₗ[Γ(X, V.1)]
      M.val.obj (op V.1) := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  exact (affinePullbackSectionsEquiv (𝟙 X) M qc U V inside).trans
    ((SheafOfModules.evaluation X.ringCatSheaf (op V.1)).mapIso
      ((Scheme.Modules.pullbackId X).app M)).toLinearEquiv

/-- Unit tensors are the actual restriction of the original section. -/
theorem affineRestrictionSectionsEquiv_unit {X : Scheme.{u}} (M : X.Modules)
    (qc : IsQuasiCoherentModule M) (U V : X.affineOpens) (inside : V.1 ≤ U.1)
    (x : M.val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    affineRestrictionSectionsEquiv M qc U V inside
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x) = M.val.map (homOfLE inside).op x := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change ((Scheme.Modules.pullbackId X).hom.app M).val.app (op V.1)
    ((affinePullbackSectionsEquiv (𝟙 X) M qc U V inside)
      ((1 : Γ(X, V.1)) ⊗ₜ[Γ(X, U.1)] x)) = _
  rw [affinePullbackSectionsEquiv_unit, affinePullbackSectionsMap_apply]
  have natural := congrArg (fun k => k
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M).val.app (op U.1) x))
    (((Scheme.Modules.pullbackId X).hom.app M).val.naturality (homOfLE inside).op)
  exact natural.trans (congrArg (fun y => M.val.map (homOfLE inside).op y)
    (pullbackId_unit_apply M U.1 x))

end SHIGURE.SchemeDescent
