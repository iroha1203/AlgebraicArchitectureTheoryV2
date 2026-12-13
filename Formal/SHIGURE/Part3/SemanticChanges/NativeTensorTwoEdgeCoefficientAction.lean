import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeData

/-! # Original ordinary Tensor coefficient transport on a variable fixed datum -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The original ordinary Tensor total fiber at a specified shared structure. -/
abbrev FixedAt (R : CommAlgCat.{0} ℤ) (data : TensorStructure R fixedSignature) :=
  FixedTotal theories.{0} names (@representative) (@representative_eq) (@sharedWitness) R data

/-- Include the original fixed models and their whole native maps. -/
noncomputable def ambientInclusion (R : CommAlgCat.{0} ℤ) (data : TensorStructure R fixedSignature) :
    FixedAt R data ⥤ TotalCategory (mixedSemantics theories.{0} R) :=
  Functor.Fiber.fiberInclusion

/-- The actual ordinary Tensor coefficient action with its whole shared datum. -/
noncomputable def fixtureCoefficient {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : TensorStructure R fixedSignature) :
    FixedAt R data ⥤ FixedAt S ((fixedDataChange b).obj data) :=
  fixedTotalCoefficientChange theories names (@representative) (@representative_eq) (@sharedWitness) b data

section AbstractSquare

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (n : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (n i) (n i)))
    (sharedNameInterpretation (n i) (n l)))
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- Given representatives preserving the shared names, the fixed coefficient functor of Setup 7.1
acts through the ambient functor after inclusion. -/
private theorem original_ambient_square :
    fixedTotalCoefficientChange E n rep rep_eq kept b data ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ mixedTotalCoefficientChange E b :=
  rfl

end AbstractSquare

/-- Every original fixed map is transported by the actual whole ambient map. -/
theorem fixtureCoefficient_native {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : TensorStructure R fixedSignature) {X Y : FixedAt R data} (f : X ⟶ Y) :
    type_of% (fixed_total_coefficient_map theories names (@representative) (@representative_eq)
      (@sharedWitness) b data (X := X) (Y := Y) f) :=
  fixed_total_coefficient_map theories names (@representative) (@representative_eq)
    (@sharedWitness) b data (X := X) (Y := Y) f

/-- The original fixed coefficient action commutes with ambient inclusion. -/
theorem fixtureCoefficient_ambient_square {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : TensorStructure R fixedSignature) :
    fixtureCoefficient b data ⋙ ambientInclusion S ((fixedDataChange b).obj data) =
      ambientInclusion R data ⋙ mixedTotalCoefficientChange theories b :=
  original_ambient_square theories names (@representative) (@representative_eq) (@sharedWitness) b data

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
