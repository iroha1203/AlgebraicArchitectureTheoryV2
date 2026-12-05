import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanCopyingFiberImages

/-! # No constant original triple on any neighborhood of the special point

The restricted sheaf arrow is the actual coefficient restriction of the
original row-generated map. Whole-test compatibility with scheme base change
identifies its fibers. Every original mixed comparison with an arbitrary
native constant function then preserves its image at both points, contradicting
the proved one-point and two-point actual scheme-theoretic fibers.
-/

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

/-- The arrow on an open neighborhood is the actual restriction of the original sheaf morphism. -/
def restrictedBooleanSheafMap (U : BooleanBase.{u}.Opens) :
    constantCarrier U.toScheme (ULift.{u} ℕ) ⟶ constantCarrier U.toScheme (ULift.{u} Bool) :=
  (Scheme.zariskiTopology.overMapPullback (Type u) U.ι).map booleanProductSheafMap

/-- The restricted original sheaf arrow retains the actual scheme base-change presentation. -/
theorem restrictedBooleanSheafMap_eq_scheme (U : BooleanBase.{u}.Opens) :
    restrictedBooleanSheafMap U =
      constantSchemeSheafMap (changeConstantMapBase U.ι booleanProductSchemeMap) :=
  constantSchemeSheafMap_baseChange U.ι booleanProductSchemeMap

/-- Its whole actual residue function is the original residue function at the included base point. -/
theorem restrictedBooleanSheafMap_residue_fun (U : BooleanBase.{u}.Opens) (p : U.toScheme) :
    residueValue (restrictedBooleanSheafMap U) p =
      residueValue booleanProductSheafMap (U.ι p) := by
  rw [restrictedBooleanSheafMap_eq_scheme]
  exact funext (residueValue_changeConstantMapBase U.ι booleanProductSchemeMap p)

/-- The actual mixed triple on the open retains the actual restricted arrow and both original constant endpoints. -/
def restrictedBooleanTriple (U : BooleanBase.{u}.Opens) :
    CopyingTheory.PrimitiveChange (B₀ := U.toScheme) (Interpretation.identity noOpsTheory) :=
  noOpsTriple (restrictedBooleanSheafMap U)

/-- The original restricted mixed triple is not comparable by endpoint isomorphisms to any native constant function. -/
theorem no_constant_triple_on_neighborhood
    (U : BooleanBase.{u}.Opens) (hp : specialPrime BooleanField ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty (CopyingTheory.PrimitiveComparison (restrictedBooleanTriple U)
      (constantPrimitiveTriple U.toScheme f)) := by
  refine ⟨fun C => ?_⟩
  let p : U.toScheme := ⟨specialPrime BooleanField, hp⟩
  obtain ⟨m, hm⟩ := every_open_neighborhood_has_coordinate U hp
  let q : U.toScheme := ⟨coordinatePrime BooleanField m, hm⟩
  have hpCard : Nat.card (Set.range (residueValue (restrictedBooleanSheafMap U) p)) = 1 := by
    rw [restrictedBooleanSheafMap_residue_fun]
    have actual := specialPrime_fiberImage_card.{u}
    rw [booleanFiberImageCard_eq_residueCard] at actual
    exact actual
  have hqCard : Nat.card (Set.range (residueValue (restrictedBooleanSheafMap U) q)) = 2 := by
    rw [restrictedBooleanSheafMap_residue_fun]
    have actual := coordinatePrime_fiberImage_card.{u} m
    rw [booleanFiberImageCard_eq_residueCard] at actual
    exact actual
  have fromP := Nat.card_congr (comparisonNativeRangeEquiv (restrictedBooleanSheafMap U) f C p)
  have fromQ := Nat.card_congr (comparisonNativeRangeEquiv (restrictedBooleanSheafMap U) f C q)
  rw [hpCard] at fromP
  rw [hqCard] at fromQ
  exact (by decide : (1 : ℕ) ≠ 2) (fromP.trans fromQ.symm)

/-- The same obstruction rules out every original comma-object isomorphism on every open neighborhood. -/
theorem no_constant_triple_commaIso_on_neighborhood
    (U : BooleanBase.{u}.Opens) (hp : specialPrime BooleanField ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((restrictedBooleanTriple U).toComma ≅ (constantPrimitiveTriple U.toScheme f).toComma) := by
  refine ⟨fun e => ?_⟩
  exact (no_constant_triple_on_neighborhood U hp X Y f).false
    (CopyingTheory.PrimitiveComparison.ofCommaIso e)

/-- No original comparison-core arrow identifies the restricted triple with any native constant triple. -/
theorem no_constant_triple_coreHom_on_neighborhood
    (U : BooleanBase.{u}.Opens) (hp : specialPrime BooleanField ∈ U)
    (X Y : Type u) (f : X → Y) :
    IsEmpty ((restrictedBooleanTriple U).toCore ⟶ (constantPrimitiveTriple U.toScheme f).toCore) := by
  refine ⟨fun e => ?_⟩
  exact (no_constant_triple_commaIso_on_neighborhood U hp X Y f).false e.iso

end SHIGURE.SemanticChanges.BooleanCopying
