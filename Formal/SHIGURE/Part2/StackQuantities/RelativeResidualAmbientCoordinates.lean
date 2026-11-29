import Formal.SHIGURE.Part2.StackQuantities.AlgebraModuleOnStack
import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraAffinePullback

/-! # Actual affine coordinate maps of Cartesian algebra families

The ring map is the original algebra transition followed by actual open
restriction. Its scalar and module-unit formulas use the original structure
morphism and adjunction, before any residual ideal or chart is chosen.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualAmbientCoordinates
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
variable {F : StackGeometry.SchemePF.{u}} (C : QuasiCoherentAlgebraOnStack F)

/-- Actual affine coordinates restrict by the original algebra transition
and the actual related-open restriction on the target test. -/
def coordinateRingHom {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    (C.algebra T).algebraSheaf.right.val.obj (op U.1) →+*
      (C.algebra T').algebraSheaf.right.val.obj (op V.1) :=
  (((C.algebra T').algebraSheaf.right.val.map (homOfLE inside).op).hom).comp
    (((C.transition f).right.val.app (op U.1)).hom)

/-- The actual coordinate map preserves the original scalars and their
actual scheme pullback on the related affine opens. -/
theorem coordinateRingHom_scalar {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (r : Γ(T.base,U.1)) :
    coordinateRingHom C f U V inside ((C.algebra T).algebraSheaf.hom.val.app (op U.1) r) =
      (C.algebra T').algebraSheaf.hom.val.app (op V.1) (f.base.appLE U.1 V.1 inside r) := by
  let A := (C.algebra T).algebraSheaf
  let B := (C.algebra T').algebraSheaf
  have h := congrArg (fun m : T.base.sheaf ⟶ ((pushforwardAlgebra f.base).obj B).right =>
    m.val.app (op U.1) r) (C.transition f).w.symm
  change (C.transition f).right.val.app (op U.1) (A.hom.val.app (op U.1) r) =
    B.hom.val.app (op (f.base ⁻¹ᵁ U.1)) (f.base.app U.1 r) at h
  have n := congrArg (fun m => m (f.base.app U.1 r)) (B.hom.val.naturality (homOfLE inside).op)
  exact (congrArg (B.right.val.map (homOfLE inside).op) h).trans n.symm

/-- Forgetting multiplication identifies the actual coordinate ring map
with the original ambient module transition applied to its pullback unit. -/
theorem coordinateRingHom_module_unit {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (x : (C.algebra T).algebraSheaf.right.val.obj (op U.1)) :
    ((algebraModuleOnStack C).transition f).val.app (op V.1)
      (affinePullbackSectionsMap f.base ((algebraModuleOnStack C).module T) U V inside x) =
        coordinateRingHom C f U V inside x := by
  let A := (C.algebra T).algebraSheaf
  let B := (C.algebra T').algebraSheaf
  let adj := (pullbackAlgebraAdjunction f.base).homEquiv A B
  have h := SymmetricAlgebraAffinePullback.algebraSectionPull_eq_module f.base
    (adj.symm (C.transition f)) U V inside x
  rewrite [← algebraModuleOnStack_transition C f] at h
  change ((algebraModuleOnStack C).transition f).val.app (op V.1)
      (affinePullbackSectionsMap f.base ((algebraModuleOnStack C).module T) U V inside x) =
    B.right.val.map (homOfLE inside).op
      ((adj (adj.symm (C.transition f))).right.val.app (op U.1) x) at h
  rewrite [Equiv.apply_symm_apply] at h
  exact h

end SHIGURE.StackQuantities.ResidualAmbientCoordinates
