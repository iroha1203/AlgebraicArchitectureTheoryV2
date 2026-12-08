import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorTotalNativeCoefficientComponents
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnitComponent

/-! # The actual coefficient unit on the rooted fixed tensor total category

## Implementation notes

The unit is the comparison induced by the original total scalar unit and the
vertical refix at its source. The reduct square lifts this comparison to the
strict fixed fiber. Constructing a unit on the separate rows would require a
further proof for arrows between their theory indices.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The ambient native unit compares into the original strict total fiber
after cancelling the actual refix at its source. -/
def rootedTotalCoefficientUnitComponent (S : Under R)
    (A : FixedTotal E names rep rep_eq kept S.right (rootedData data S)) :
    (rootedTotalCoefficient E names rep rep_eq kept data (𝟙 S)).obj A ≅ A := by
  let p := fixedTotalReduct E names rep rep_eq kept S.right
  let changed := (fixedTotalCoefficientChange E names rep rep_eq kept
    (𝟙 S.right) (rootedData data S)).obj A
  let moved := rebaseTotalPoint E names rep rep_eq kept S.right (rootedDataMap data (𝟙 S)) changed
  let unit := (mixedTotalCoefficientUnit E S.right).app A.val
  change moved.1 ≅ A
  refine NativeFixedReduct.compareFixedTargets p moved.2.val unit ?_
  calc
    _ = p.map (fixedTotalNativeUnit E names rep rep_eq kept S.right (rootedData data S) A).hom ≫
          eqToHom A.property :=
      congrArg (fun a : changed.val ⟶ A.val => p.map a ≫ eqToHom A.property)
        (mixedTotalCoefficientUnit_component E names rep rep_eq kept S.right (rootedData data S) A)
    _ = eqToHom changed.property ≫ (fixedDataUnit S.right (rootedData data S)).hom :=
      fixed_total_native_unit_square E names rep rep_eq kept S.right (rootedData data S) A
    _ = eqToHom changed.property ≫ (rootedDataMap data (𝟙 S)).hom :=
      congrArg (fun e => eqToHom changed.property ≫ e.hom) (rootedDataMap_id data S).symm
    _ = _ := moved.2.property.symm

/-- The fixed unit is natural on all total maps, including maps between
distinct theory indices. -/
def rootedTotalCoefficientUnit (S : Under R) :
    rootedTotalCoefficient E names rep rep_eq kept data (𝟙 S) ≅
      𝟭 (FixedTotal E names rep rep_eq kept S.right (rootedData data S)) := by
  let incl : FixedTotal E names rep rep_eq kept S.right (rootedData data S) ⥤
      TotalCategory (mixedSemantics E S.right) :=
    Functor.Fiber.fiberInclusion
  let refixed := rootedTotalCoefficientInclusion E names rep rep_eq kept data (𝟙 S)
  let native := Functor.isoWhiskerLeft incl (mixedTotalCoefficientUnit E S.right)
  refine NatIso.ofComponents (rootedTotalCoefficientUnitComponent E names rep rep_eq kept data S) ?_
  intro A B H
  exact Subtype.ext ((refixed.symm ≪≫ native).hom.naturality H)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
