import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointModelMaps

/-! # Original fixed endpoint arrows from actual mixed arrows

Definition 2.2's identity condition is inherited from the actual mixed
arrow at each shared sort. Construction 7.5 identifies those sorts with
both original fixed inclusions. This generates each endpoint's fixed
condition without an extra compatibility certificate.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Fixed-carrier API helper: a literal sort equality transports an existing identity component, independently of the equality proof. -/
private theorem fixes_at_equal_sort {S : Signature.{u}} (U V : Structure S)
    (g : StructureMap U V) {s t : S.SortType} (same : s = t)
    (atTarget : U.carrier t = V.carrier t)
    (fixes : ∀ x, g.onSort t x = cast atTarget x)
    (atSource : U.carrier s = V.carrier s) : ∀ x, g.onSort s x = cast atSource x := by
  cases same
  exact fixes

/-- Every original source fixed carrier is fixed by the endpoint map, using only the original mixed-arrow condition. -/
theorem leftModelMap_fixes (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') :
    FixedModel.FixesCarriers (readSource f D C) (readSource f D C') (leftModelMap f g.modelHom) := by
  intro k x
  rw [leftModelMap_apply]
  exact fixes_at_equal_sort C.model.obj C'.model.obj g.modelHom.hom
    (left_fixed P.names.val.onSort Q.names.val.onSort P.names.property.1 k)
    ((C.carrier_eq k).trans (C'.carrier_eq k).symm) (g.fixes k)
    (((readSource f D C).carrier_eq k).trans ((readSource f D C').carrier_eq k).symm) x

/-- Every independent target fixed carrier inherits the same original mixed-arrow identity condition. -/
theorem rightModelMap_fixes (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') :
    FixedModel.FixesCarriers (readTarget f D C) (readTarget f D C') (rightModelMap f g.modelHom) := by
  intro k x
  rw [rightModelMap_apply]
  exact fixes_at_equal_sort C.model.obj C'.model.obj g.modelHom.hom
    (right_fixed P.names.val.onSort Q.names.val.onSort Q.names.property.1 k)
    ((C.carrier_eq k).trans (C'.carrier_eq k).symm) (g.fixes k)
    (((readTarget f D C).carrier_eq k).trans ((readTarget f D C').carrier_eq k).symm) x

/-- Read the whole original source FixedHom from every actual mixed fixed-model arrow. -/
def readSourceMap (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : FixedModel.Hom (readSource f D C) (readSource f D C') :=
  FixedModel.Hom.mk (leftModelMap f g.modelHom) (leftModelMap_fixes f D g)

/-- Read the independently interpreted whole target FixedHom from every actual mixed fixed-model arrow. -/
def readTargetMap (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : FixedModel.Hom (readTarget f D C) (readTarget f D C') :=
  FixedModel.Hom.mk (rightModelMap f g.modelHom) (rightModelMap_fixes f D g)

/-- Source-arrow API: its whole underlying model arrow is the original typed source restriction. -/
theorem readSourceMap_modelHom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : (readSourceMap f D g).modelHom = leftModelMap f g.modelHom := rfl

/-- Target-arrow API: its whole underlying model arrow is the independent typed target restriction. -/
theorem readTargetMap_modelHom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : (readTargetMap f D g).modelHom = rightModelMap f g.modelHom := rfl

/-- Every original source component of the read FixedHom is exactly its original mixed-arrow value. -/
theorem readSourceMap_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') (s : P.theory.signature.SortType)
    (x : (readSource f D C).model.obj.carrier s) :
    (readSourceMap f D g).modelHom.hom.onSort s x = g.modelHom.hom.onSort (leftSort P Q s) x :=
  leftModelMap_apply f g.modelHom s x

/-- Every original target component is independently the mixed-arrow value at the original target sort. -/
theorem readTargetMap_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') (s : Q.theory.signature.SortType)
    (x : (readTarget f D C).model.obj.carrier s) :
    (readTargetMap f D g).modelHom.hom.onSort s x = g.modelHom.hom.onSort (rightSort P Q s) x :=
  rightModelMap_apply f g.modelHom s x

end SHIGURE.SemanticChanges.LiteralMixed
