import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAction

/-! # Read the actual rooted total compositor in the native total category -/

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

/-- Both actual rebases compare with the native iterated total extension. -/
def rootedTotalCoefficientIteratedInclusion {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    Functor.Fiber.fiberInclusion ⋙
        (mixedTotalCoefficientChange E f.right ⋙ mixedTotalCoefficientChange E g.right) ≅
      (rootedTotalCoefficient E names rep rep_eq kept data f ⋙
        rootedTotalCoefficient E names rep rep_eq kept data g) ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerRight (rootedTotalCoefficientInclusion E names rep rep_eq kept data f)
      (mixedTotalCoefficientChange E g.right) ≪≫
    Functor.isoWhiskerLeft (rootedTotalCoefficient E names rep rep_eq kept data f)
      (rootedTotalCoefficientInclusion E names rep rep_eq kept data g)

/-- The native total tower and the actual vertical rebases identify the
included iterated and direct rooted functors. -/
def rootedTotalCoefficientTowerInclusion {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    (rootedTotalCoefficient E names rep rep_eq kept data f ⋙
      rootedTotalCoefficient E names rep rep_eq kept data g) ⋙ Functor.Fiber.fiberInclusion ≅
      rootedTotalCoefficient E names rep rep_eq kept data (f ≫ g) ⋙ Functor.Fiber.fiberInclusion :=
  (rootedTotalCoefficientIteratedInclusion E names rep rep_eq kept data f g).symm ≪≫
    Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion
      (mixedTotalCoefficientComposition E f.right g.right) ≪≫
    rootedTotalCoefficientInclusion E names rep rep_eq kept data (f ≫ g)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
