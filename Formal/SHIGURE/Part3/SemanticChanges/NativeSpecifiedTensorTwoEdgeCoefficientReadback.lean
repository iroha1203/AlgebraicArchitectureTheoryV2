import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficientAction

/-! # The original ambient images of native fixed specified coefficient transport -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

section AbstractSquare
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Specified.Presentation k) (n : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Specified.Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (keep : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (n i))).program (RawShared.inclusion (n l)).program)
  (keepRel : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((n i).val.onRel r) = (n l).val.onRel r)
  (keepPart : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((n i).val.onPartial p) = (n l).val.onPartial p)
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K)

/-- Inclusion and coefficient change agree before the original native theory is instantiated. -/
private theorem original_ambient_square :
    fixedTotalCoefficientChange E n rep rep_eq keep keepRel keepPart b data ⋙
        Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ mixedTotalCoefficientChange E b :=
  rfl

end AbstractSquare

/-- Every map of the whole specified fiber has its original ambient scalar extension. -/
theorem coefficient_native {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : AdmissibleDiagrams R NativeGateExamples.fixedSignature)
    {X Y : Fixed R data} (f : X ⟶ Y) :
    type_of% (fixed_total_coefficient_map theories names (@representative) (@representative_eq) (@kept)
      (@keptRelations) (@keptPartials) b data (X := X) (Y := Y) f) :=
  fixed_total_coefficient_map theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) b data (X := X) (Y := Y) f

/-- Forgetting the fixed equation commutes with the actual specified coefficient extension. -/
theorem coefficient_ambient_square {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : AdmissibleDiagrams R NativeGateExamples.fixedSignature) :
    coefficient b data ⋙ ambientInclusion S ((admissibleDataChange b).obj data) =
      ambientInclusion R data ⋙ mixedTotalCoefficientChange theories b :=
  original_ambient_square theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) b data

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
