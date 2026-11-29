import Formal.SHIGURE.Part2.StackQuantities.FixedSetProblem
import Formal.SHIGURE.Part2.StackQuantities.PrimitivePredicateExamples

/-! # Actual primitive-structure predicate tests

Definition 6.9 is tested on nonempty constant Boolean sheaves and the
structure module on every test scheme over the nonzero integer base.

## Implementation notes

The negative data change transitions or operations, retaining the actual
carriers. Constant sheaves are described by locally constant sections so
that all failures can be tested on the same nonempty affine scheme.
-/

noncomputable section

namespace SHIGURE.StackQuantities.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent

/-- The represented nonempty arithmetic base used by the primitive examples. -/
abbrev integerBaseStack := StackGeometry.representedScheme (Spec (CommRingCat.of ℤ))

/-- The actual constant Boolean sheaf on a test scheme. -/
def booleanSheaf (X : Scheme.{0}) : FppfSetCarrier X :=
  ⟨splitSetPresheaf X Bool, splitSetPresheaf_isSheaf _ _⟩

/-- Pullback keeps the locally constant sections on a slice-map's domain. -/
def booleanPullbackIso {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (fppfTopology.overMapPullback (Type 0) f).obj (booleanSheaf X) ≅ booleanSheaf Y where
  hom := ⟨{ app := fun _ s => s, naturality := by intros; rfl }⟩
  inv := ⟨{ app := fun _ s => s, naturality := by intros; rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Mapping actual Boolean labels is natural on all local sections. -/
def booleanSheafMap (X : Scheme.{0}) (g : Bool → Bool) : booleanSheaf X ⟶ booleanSheaf X :=
  ⟨{ app := fun _ s => s.map g, naturality := by intros; rfl }⟩

/-- Negation is an automorphism of the actual constant Boolean sheaf. -/
def booleanNegIso (X : Scheme.{0}) : booleanSheaf X ≅ booleanSheaf X where
  hom := booleanSheafMap X Bool.not
  inv := booleanSheafMap X Bool.not
  hom_inv_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    apply LocallyConstant.ext
    intro x
    exact Bool.not_not _
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    apply LocallyConstant.ext
    intro x
    exact Bool.not_not _

/-- One structure-module carrier with canonical pullback comparisons. -/
def exampleUnitModule : ModuleOnStackData integerBaseStack where
  module T := unitModule T.base
  transition f := (RealizationFamilies.unitModulePullbackIso f.base).hom

/-- The unit family satisfies all original module-carrier requirements. -/
theorem exampleUnitModule_valid : exampleUnitModule.IsQuasiCoherent ∧
    exampleUnitModule.IsCartesian ∧ exampleUnitModule.IsCoherent := by
  refine ⟨fun T => RealizationFamilies.unitModule_isQuasiCoherent T.base, ?_, ?_, ?_⟩
  · intro T T' f
    change IsIso (RealizationFamilies.unitModulePullbackIso f.base).hom
    infer_instance
  · intro T
    exact RealizationFamilies.unitModulePullbackIso_id T.base
  · intro T₀ T₁ T₂ f g
    change (RealizationFamilies.unitModulePullbackIso (f.base ≫ g.base)).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (unitModule T₂.base) ≫
        (Scheme.Modules.pullback f.base).map (RealizationFamilies.unitModulePullbackIso g.base).hom ≫
          (RealizationFamilies.unitModulePullbackIso f.base).hom
    rw [RealizationFamilies.unitModulePullbackIso_comp g.base f.base]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Nonempty primitive sorts with a linear identity and a named false element. -/
def integerBooleanStructure : PrimitiveStructureOnStack integerBaseStack ℤ where
  ModuleSort := PUnit
  SetSort := PUnit
  linearSignature := {
    Symbol := PUnit
    source _ := .module PUnit.unit
    target _ := .module PUnit.unit }
  setSignature := {
    Symbol := PUnit
    arity _ := 0
    input _ := Fin.elim0
    output _ := PUnit.unit }
  moduleCarrier _ := exampleUnitModule
  setCarrier T _ := booleanSheaf T.base
  setTransition f _ := (booleanPullbackIso f.base).hom
  operation _ _ _ := 𝟙 _
  setOperation _ _ := ⟨{
    app U _ := LocallyConstant.const U.unop.left false
    naturality := by intros; rfl }⟩
  baseMap T := T.fiber.down.as

/-- Both genuine primitive sorts have admissible actual sheaf carriers. -/
theorem integerBooleanStructure_admissible : integerBooleanStructure.HasAdmissibleCarriers := by
  refine ⟨fun _ => exampleUnitModule_valid, ?_⟩
  intro T T' f j
  change IsIso (booleanPullbackIso f.base).hom
  infer_instance

/-- Identity linear operations commute with actual unit pullback comparisons. -/
theorem integerBooleanStructure_operations : integerBooleanStructure.PreservesOperations := by
  intro admissible T T' f hD hD' o
  change (Scheme.Modules.pullback f.base).map (𝟙 (unitModule T.base)) ≫ _ = _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

/-- The named false element is preserved on every test scheme. -/
theorem integerBooleanStructure_setOperations : integerBooleanStructure.PreservesSetOperations := by
  intro T T' f o
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U s
  apply LocallyConstant.ext
  intro x
  rfl

/-- The actual constant-sheaf transitions satisfy both coherence equations. -/
theorem integerBooleanStructure_setCoherent : integerBooleanStructure.SetTransitionsCoherent := by
  constructor
  · intro T j
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    rfl
  · intro T₀ T₁ T₂ f g j
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    rfl

/-- The represented test fibers impose the required coefficient compatibility. -/
theorem integerBooleanStructure_baseCompatible : integerBooleanStructure.BaseCompatible := by
  intro T T' f
  change f.base ≫ T.fiber.down.as = T'.fiber.down.as
  exact (Discrete.eq_of_hom f.fiber).symm

/-- The identity integer test has a nonempty affine underlying space. -/
def integerBooleanPoint : CoGrothendieck integerBaseStack :=
  ⟨Spec (CommRingCat.of ℤ), fixedSetBasePoint⟩

/-- Flipping every transition retains invertibility but changes the specified datum. -/
def flippedBooleanStructure : PrimitiveStructureOnStack integerBaseStack ℤ :=
  { integerBooleanStructure with
    setTransition := fun f _ => (booleanPullbackIso f.base).hom ≫ (booleanNegIso _).hom }

/-- Flipped Boolean transitions retain all admissible carrier conditions. -/
theorem flippedBooleanStructure_admissible : flippedBooleanStructure.HasAdmissibleCarriers := by
  refine ⟨fun _ => exampleUnitModule_valid, ?_⟩
  intro T T' f j
  change IsIso ((booleanPullbackIso f.base).hom ≫ (booleanNegIso _).hom)
  infer_instance

/-- Evaluation at the arithmetic identity slice detects a false/true mismatch. -/
private theorem boolean_constant_false_ne_true :
    (LocallyConstant.const integerBooleanPoint.base false) ≠
      LocallyConstant.const integerBooleanPoint.base true := by
  intro h
  have e := congrArg (fun s : LocallyConstant integerBooleanPoint.base Bool =>
    s (show Spec (CommRingCat.of ℤ) from ⟨⊥, Ideal.isPrime_bot⟩)) h
  exact Bool.false_ne_true e

/-- Invertible flipped transitions fail the actual identity coherence equation. -/
theorem flippedBooleanStructure_not_setCoherent : ¬ flippedBooleanStructure.SetTransitionsCoherent := by
  intro h
  have e := congrArg (fun f => f.val.app (op (Over.mk (𝟙 integerBooleanPoint.base)))
    (LocallyConstant.const integerBooleanPoint.base false)) (h.1 integerBooleanPoint PUnit.unit)
  exact boolean_constant_false_ne_true e.symm

/-- The flipped transition sends the original false operation to true. -/
theorem flippedBooleanStructure_not_setOperations : ¬ flippedBooleanStructure.PreservesSetOperations := by
  intro h
  let U : Over integerBooleanPoint.base := Over.mk (𝟙 _)
  have e := h (𝟙 integerBooleanPoint) PUnit.unit
  have value := congrArg (fun f => f.val.app (op U)
    ((show booleanSheaf integerBooleanPoint.base ⟶
      Limits.piObj (fun i : Fin 0 => booleanSheaf integerBooleanPoint.base) from
        Limits.Pi.lift (fun i => Fin.elim0 i)).val.app (op U)
      (LocallyConstant.const integerBooleanPoint.base false))) e
  exact boolean_constant_false_ne_true value.symm

/-- A noninvertible constant transition on the same two-element sheaf. -/
def collapsedBooleanStructure : PrimitiveStructureOnStack integerBaseStack ℤ :=
  { integerBooleanStructure with
    setTransition := fun f _ => (booleanPullbackIso f.base).hom ≫
      booleanSheafMap _ (fun _ => false) }

/-- Collapsing the two actual Boolean sections violates carrier admissibility. -/
theorem collapsedBooleanStructure_not_admissible :
    ¬ collapsedBooleanStructure.HasAdmissibleCarriers := by
  intro h
  let f := collapsedBooleanStructure.setTransition (𝟙 integerBooleanPoint) PUnit.unit
  haveI : IsIso f := h.2 (𝟙 integerBooleanPoint) PUnit.unit
  let a : booleanSheaf integerBooleanPoint.base ⟶
      (fppfTopology.overMapPullback (Type 0) (𝟙 integerBooleanPoint.base)).obj
        (booleanSheaf integerBooleanPoint.base) :=
    booleanSheafMap _ (fun _ => false) ≫ (booleanPullbackIso (𝟙 _)).inv
  let b : booleanSheaf integerBooleanPoint.base ⟶
      (fppfTopology.overMapPullback (Type 0) (𝟙 integerBooleanPoint.base)).obj
        (booleanSheaf integerBooleanPoint.base) :=
    booleanSheafMap _ (fun _ => true) ≫ (booleanPullbackIso (𝟙 _)).inv
  have eq : a ≫ f = b ≫ f := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    apply LocallyConstant.ext
    intro x
    rfl
  have eq' := (cancel_mono f).mp eq
  have value := congrArg (fun g => g.val.app (op (Over.mk (𝟙 integerBooleanPoint.base)))
    (LocallyConstant.const integerBooleanPoint.base false)) eq'
  exact boolean_constant_false_ne_true value

/-- The original labels split on every test; the named operation remains false. -/
def integerBooleanChart (T : CoGrothendieck integerBaseStack) :
    CommonSplittingChart integerBooleanStructure T where
  Label _ := Bool
  split _ := Iso.refl _
  setMap _ _ := false

/-- The actual global chart preserves the nonempty primitive operation signature. -/
theorem integerBooleanChart_operations (T : CoGrothendieck integerBaseStack) :
    (integerBooleanChart T).PreservesOperations := by
  intro o
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U s
  apply LocallyConstant.ext
  intro x
  rfl

/-- The same splitting, with a different declared Boolean operation. -/
def wrongBooleanChart : CommonSplittingChart integerBooleanStructure integerBooleanPoint :=
  { integerBooleanChart integerBooleanPoint with setMap := fun _ _ => true }

/-- Changing only the label operation fails the actual chart-preservation predicate. -/
theorem wrongBooleanChart_not_operations : ¬ wrongBooleanChart.PreservesOperations := by
  intro h
  let U : Over integerBooleanPoint.base := Over.mk (𝟙 _)
  have e := h PUnit.unit
  have value := congrArg (fun f => f.val.app (op U)
    ((show booleanSheaf integerBooleanPoint.base ⟶
      Limits.piObj (fun i : Fin 0 => booleanSheaf integerBooleanPoint.base) from
        Limits.Pi.lift (fun i => Fin.elim0 i)).val.app (op U)
      (LocallyConstant.const integerBooleanPoint.base false))) e
  exact boolean_constant_false_ne_true value.symm

end SHIGURE.StackQuantities.Examples
