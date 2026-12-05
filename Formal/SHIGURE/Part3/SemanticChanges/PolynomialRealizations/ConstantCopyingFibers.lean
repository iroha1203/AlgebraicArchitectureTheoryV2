import Formal.SHIGURE.Part2.Recovery.RelativeSchemeMaps
import Mathlib.AlgebraicGeometry.Fiber

/-! # Actual copying maps and their residue-field fibers

A map of constant schemes gives an actual morphism of the original relative
Zariski sheaves. Its evaluation on every test is computed from the same scheme
map. The scheme-theoretic fiber is identified with its constant labels, and
the residue-test calculation is proved to be the same map.

## Implementation notes

All fiber constructions use mathlib's residue-field pullback or actual section
evaluation. The generic endpoint-isomorphism calculation allows arbitrary
carrier types in the base scheme's universe. No image-cardinality conclusion
is included as input data.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.Copying

variable {S : Scheme.{u}} {X Y Z : Type u}

/-- The actual relative sheaf morphism represented by an original constant-scheme map. -/
def constantSchemeSheafMap
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) :
    constantCarrier S X ⟶ constantCarrier S Y :=
  (constantCarrierIso S X).inv ≫ relativePointsMap h ≫ (constantCarrierIso S Y).hom

/-- On each whole test section, the sheaf map reads the original composite scheme point. -/
theorem constantSchemeSheafMap_app_label
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y)
    (T : Over S) (xs : LocallyConstant T.left X) :
    (constantSchemeSheafMap h).val.app (op T) xs =
      labelOfPoint (pointOfLabel xs ≫ h) := by
  change constantPointLabelsEquiv T Y
    (relativePointsEquiv S T (constantSchemeOver S Y)
      ((relativePointsMap h).val.app (op T) ((constantCarrierIso S X).inv.val.app (op T) xs))) = _
  rw [relativePointsMap_app]
  rfl

/-- All-test evaluation retains both the original input label and the structural point in the base. -/
theorem constantSchemeSheafMap_app_apply
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y)
    (T : Over S) (xs : LocallyConstant T.left X) (t : T.left) :
    (show LocallyConstant T.left Y from (constantSchemeSheafMap h).val.app (op T) xs) t =
      stateLabel (h.left (stateInclusion S X (xs t) (T.hom t))) := by
  rw [constantSchemeSheafMap_app_label]
  change stateLabel (h.left ((pointOfLabel xs).left t)) = _
  have hx := congrArg (fun l : LocallyConstant T.left X => l t) (labelOfPoint_pointOfLabel xs)
  change stateLabel ((pointOfLabel xs).left t) = xs t at hx
  have hw := congrArg (fun k : T.left ⟶ S => k t) (Over.w (pointOfLabel xs))
  change (constantSchemeOver S X).hom ((pointOfLabel xs).left t) = T.hom t at hw
  have hp := stateInclusion_label_over ((pointOfLabel xs).left t)
  rw [hx, hw] at hp
  exact congrArg (fun z => stateLabel (h.left z)) hp.symm

/-- Points over a fixed base point of the constant scheme are exactly its original labels. -/
def constantPointFiberLabelsEquiv (S : Scheme.{u}) (X : Type u) (p : S) :
    ((constantSchemeOver S X).hom ⁻¹' {p}) ≃ X where
  toFun z := stateLabel z.val
  invFun x := ⟨stateInclusion S X x p, by
    have h := congrArg (fun k : S ⟶ S => k p) (stateInclusion_over S X x)
    exact h⟩
  left_inv z := by
    apply Subtype.ext
    have h := stateInclusion_label_over z.val
    rw [z.property] at h
    exact h
  right_inv x := stateLabel_inclusion x p

/-- The actual scheme-theoretic residue-field fiber of a constant scheme has its original labels. -/
def constantFiberLabelsEquiv (S : Scheme.{u}) (X : Type u) (p : S) :
    ((constantSchemeOver S X).hom.fiber p) ≃ X :=
  ((constantSchemeOver S X).hom.fiberHomeo p).toEquiv.trans
    (constantPointFiberLabelsEquiv S X p)

/-- The label read from a scheme-theoretic fiber is the label of its actual projection. -/
theorem constantFiberLabelsEquiv_apply (p : S)
    (z : (constantSchemeOver S X).hom.fiber p) :
    constantFiberLabelsEquiv S X p z =
      stateLabel ((constantSchemeOver S X).hom.fiberι p z) := rfl

/-- The inverse label identification projects to the original named summand over that point. -/
theorem fiberι_constantFiberLabelsEquiv_symm (p : S) (x : X) :
    (constantSchemeOver S X).hom.fiberι p ((constantFiberLabelsEquiv S X p).symm x) =
      stateInclusion S X x p :=
  (constantSchemeOver S X).hom.fiberι_fiberHomeo_symm p
    ((constantPointFiberLabelsEquiv S X p).symm x)

/-- The original over-map induces an actual map between the scheme-theoretic fibers. -/
def schemeFiberMap (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) (p : S) :
    (constantSchemeOver S X).hom.fiber p ⟶ (constantSchemeOver S Y).hom.fiber p :=
  ((relativeSchemePullback (S.fromSpecResidueField p)).map h).left

/-- The actual fiber map commutes with the original scheme projections. -/
@[reassoc] theorem schemeFiberMap_fiberι
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) (p : S) :
    schemeFiberMap h p ≫ (constantSchemeOver S Y).hom.fiberι p =
      (constantSchemeOver S X).hom.fiberι p ≫ h.left :=
  relativeSchemeProjection_map (S.fromSpecResidueField p) h

/-- The actual scheme-theoretic fiber map reads the coefficient-selected label of the original arrow. -/
theorem schemeFiberMap_labels
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) (p : S) (x : X) :
    constantFiberLabelsEquiv S Y p
        (schemeFiberMap h p ((constantFiberLabelsEquiv S X p).symm x)) =
      stateLabel (h.left (stateInclusion S X x p)) := by
  rw [constantFiberLabelsEquiv_apply]
  have hproj := congrArg
    (fun k : (constantSchemeOver S X).hom.fiber p ⟶ constantScheme S Y =>
      k ((constantFiberLabelsEquiv S X p).symm x)) (schemeFiberMap_fiberι h p)
  change (constantSchemeOver S Y).hom.fiberι p
      (schemeFiberMap h p ((constantFiberLabelsEquiv S X p).symm x)) =
    h.left ((constantSchemeOver S X).hom.fiberι p ((constantFiberLabelsEquiv S X p).symm x)) at hproj
  rw [hproj, fiberι_constantFiberLabelsEquiv_symm]

/-- The actual relative test at the residue field of the chosen base point. -/
def residueTest (S : Scheme.{u}) (p : S) : Over S :=
  Over.mk (S.fromSpecResidueField p)

/-- The actual residue test has the unique point of the spectrum of its residue field. -/
instance residueTestUnique (S : Scheme.{u}) (p : S) : Unique (residueTest S p).left := by
  change Unique (Spec (S.residueField p))
  infer_instance

/-- Every actual point of the residue test maps to its specified original base point. -/
theorem residueTest_hom_apply (S : Scheme.{u}) (p : S) (z : (residueTest S p).left) :
    (residueTest S p).hom z = p :=
  S.fromSpecResidueField_apply p z

/-- A section of a constant carrier on the one-point residue test is exactly an original label. -/
def residueConstantEquiv (S : Scheme.{u}) (X : Type u) (p : S) :
    (constantCarrier S X).val.obj (op (residueTest S p)) ≃ X where
  toFun xs := (show LocallyConstant (residueTest S p).left X from xs) default
  invFun x := LocallyConstant.const _ x
  left_inv xs := by
    apply LocallyConstant.ext
    intro t
    exact congrArg (fun t => (show LocallyConstant (residueTest S p).left X from xs) t)
      (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- Read an arbitrary original carrier sheaf map through actual residue-test evaluation. -/
def residueValue (h : constantCarrier S X ⟶ constantCarrier S Y) (p : S) (x : X) : Y :=
  residueConstantEquiv S Y p
    (h.val.app (op (residueTest S p)) ((residueConstantEquiv S X p).symm x))

/-- Residue evaluation of the represented map agrees with the original scheme-arrow label. -/
theorem residueValue_constantSchemeSheafMap
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) (p : S) (x : X) :
    residueValue (constantSchemeSheafMap h) p x =
      stateLabel (h.left (stateInclusion S X x p)) := by
  let t : (residueTest S p).left := default
  change (show LocallyConstant (residueTest S p).left Y from
    (constantSchemeSheafMap h).val.app (op (residueTest S p))
      (LocallyConstant.const _ x)) t = _
  have htest := constantSchemeSheafMap_app_apply h (residueTest S p)
    (LocallyConstant.const _ x) t
  change (show LocallyConstant (residueTest S p).left Y from
    (constantSchemeSheafMap h).val.app (op (residueTest S p))
      (LocallyConstant.const _ x)) t =
    stateLabel (h.left (stateInclusion S X x ((residueTest S p).hom t))) at htest
  exact htest.trans (congrArg (fun z => stateLabel (h.left (stateInclusion S X x z)))
    (residueTest_hom_apply S p t))

/-- Actual residue-test evaluation and the actual scheme-theoretic fiber map are the same on labels. -/
theorem residueValue_eq_schemeFiberMap
    (h : constantSchemeOver S X ⟶ constantSchemeOver S Y) (p : S) (x : X) :
    residueValue (constantSchemeSheafMap h) p x =
      constantFiberLabelsEquiv S Y p
        (schemeFiberMap h p ((constantFiberLabelsEquiv S X p).symm x)) := by
  rw [residueValue_constantSchemeSheafMap, schemeFiberMap_labels]

/-- The residue value of a native constant map is its actual original carrier function. -/
@[simp] theorem residueValue_constantCarrierMap (f : X → Y) (p : S) (x : X) :
    residueValue (constantCarrierMap S f) p x = f x := by
  change (LocallyConstant.map f (LocallyConstant.const (residueTest S p).left x)) default = f x
  rfl

/-- Identity sheaf maps act identically on every actual residue value. -/
@[simp] theorem residueValue_id (p : S) (x : X) :
    residueValue (𝟙 (constantCarrier S X)) p x = x := by
  exact (residueConstantEquiv S X p).apply_symm_apply x

/-- Composition of original sheaf maps composes their actual residue values. -/
theorem residueValue_comp (h : constantCarrier S X ⟶ constantCarrier S Y)
    (k : constantCarrier S Y ⟶ constantCarrier S Z) (p : S) (x : X) :
    residueValue (h ≫ k) p x = residueValue k p (residueValue h p x) := by
  simp only [residueValue, Equiv.symm_apply_apply, Sheaf.comp_val, NatTrans.comp_app,
    CategoryTheory.types_comp_apply]

/-- Every actual endpoint sheaf isomorphism induces a bijection at the original residue test. -/
def residueValueIso (e : constantCarrier S X ≅ constantCarrier S Y) (p : S) : X ≃ Y where
  toFun := residueValue e.hom p
  invFun := residueValue e.inv p
  left_inv x := by
    rw [← residueValue_comp, e.hom_inv_id, residueValue_id]
  right_inv y := by
    rw [← residueValue_comp, e.inv_hom_id, residueValue_id]

/-- The original Boolean forgetful sheaf map, with two distinct source labels. -/
def booleanForget (S : Scheme.{u}) :
    constantCarrier S (ULift.{u} Bool) ⟶ constantCarrier S PUnit.{u+1} :=
  constantCarrierMap S (fun _ => PUnit.unit)

/-- Actual residue evaluation retains the noninjectivity of the original Boolean forgetful map. -/
theorem booleanForget_residue_not_injective (S : Scheme.{u}) (p : S) :
    ¬ Function.Injective (residueValue (booleanForget S) p) := by
  intro h
  have he : (ULift.up false : ULift.{u} Bool) = ULift.up true := h rfl
  exact Bool.false_ne_true (congrArg ULift.down he)

end SHIGURE.SemanticChanges.BooleanCopying
