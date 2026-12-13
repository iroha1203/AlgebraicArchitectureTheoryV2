import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CopyingTriplesWithoutPrimitives

/-! # Base change of constant endpoints, represented maps and residue values -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- Restricting an independently constant endpoint is the original constant endpoint over the new base. -/
theorem noOpsEndpoint_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) (X : Type u) :
    (restrictCopyingCoefficients noOpsTheory b).obj (noOpsEndpoint S X) = noOpsEndpoint S' X := rfl

/-- Coefficient restriction of the actual represented sheaf arrow is the actual scheme base-change arrow. -/
theorem constantSchemeSheafMap_baseChange {S S' : Scheme.{u}} {X Y : Type u}
    (b : S' ⟶ S) (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) :
    (show constantCarrier S' X ⟶ constantCarrier S' Y from
      (Scheme.zariskiTopology.overMapPullback (Type u) b).map (constantSchemeSheafMap h)) =
      constantSchemeSheafMap (changeConstantMapBase b h) := by
  ext T xs
  apply LocallyConstant.ext
  intro t
  let l : LocallyConstant T.unop.left X := xs
  change
    (show LocallyConstant T.unop.left Y from
      (constantSchemeSheafMap h).val.app (op (Over.mk (T.unop.hom ≫ b))) l) t =
    (show LocallyConstant T.unop.left Y from
      (constantSchemeSheafMap (changeConstantMapBase b h)).val.app T l) t
  have left := constantSchemeSheafMap_app_apply h (Over.mk (T.unop.hom ≫ b)) l t
  have right := constantSchemeSheafMap_app_apply (changeConstantMapBase b h) T.unop l t
  have base := stateLabel_changeConstantMapBase b h
    (stateInclusion S' X (l t) (T.unop.hom t))
  have inclusion := congrArg
    (fun k : S' ⟶ constantScheme S X => k (T.unop.hom t))
    (stateInclusion_mapConstantBase b X (l t))
  change mapConstantBase b X (stateInclusion S' X (l t) (T.unop.hom t)) =
    stateInclusion S X (l t) (b (T.unop.hom t)) at inclusion
  exact left.trans ((base.trans (congrArg (fun z => stateLabel (h.left z)) inclusion)).symm.trans right.symm)

/-- The native residue value of the changed scheme arrow is the original value at its actual base point. -/
theorem residueValue_changeConstantMapBase {S S' : Scheme.{u}} {X Y : Type u}
    (b : S' ⟶ S) (h : constantSchemeOver S X ⟶ constantSchemeOver S Y)
    (p : S') (x : X) :
    residueValue (constantSchemeSheafMap (changeConstantMapBase b h)) p x =
      residueValue (constantSchemeSheafMap h) (b p) x := by
  have source := residueValue_constantSchemeSheafMap (changeConstantMapBase b h) p x
  have base := stateLabel_changeConstantMapBase b h (stateInclusion S' X x p)
  have inclusion := congrArg (fun k : S' ⟶ constantScheme S X => k p)
    (stateInclusion_mapConstantBase b X x)
  change mapConstantBase b X (stateInclusion S' X x p) = stateInclusion S X x (b p) at inclusion
  exact source.trans ((base.trans (congrArg (fun z => stateLabel (h.left z)) inclusion)).trans
    (residueValue_constantSchemeSheafMap h (b p) x).symm)

/-- A ring equivalence gives an actual scheme isomorphism with the contravariant orientation. -/
def schemeIsoOfRingEquiv {R T : Type u} [CommRing R] [CommRing T] (r : R ≃+* T) :
    Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of R) :=
  Scheme.Spec.mapIso r.toCommRingCatIso.op

end SHIGURE.SemanticChanges.BooleanCopying
