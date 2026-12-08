import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorDataIsoTotalPoint
import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation

/-! # Refixing every model and map of the actual tensor total category -/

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
  (R : CommAlgCat.{u} k) {D D' : TensorStructure R K} (e : D ≅ D')

/-- Refix the entire native total category at the specified target datum.
The total vertical comparisons conjugate all original total maps. -/
def rebaseTotal :
    FixedTotal E names rep rep_eq kept R D ⥤ FixedTotal E names rep rep_eq kept R D' :=
  NativeFixedReduct.conjugateFiberMaps (fixedTotalReduct E names rep rep_eq kept R) e
    (rebaseTotalPoint E names rep rep_eq kept R e)

/-- Refixed whole maps compare to the original whole maps through the actual
native total isomorphisms, naturally on every input map. -/
def rebaseTotalInclusion : Functor.Fiber.fiberInclusion ≅
    rebaseTotal E names rep rep_eq kept R e ⋙ Functor.Fiber.fiberInclusion :=
  NativeFixedReduct.conjugateFiberInclusion (fixedTotalReduct E names rep rep_eq kept R) e
    (rebaseTotalPoint E names rep rep_eq kept R e)

/-- The complete original total map is used, including its theory arrow and
all of its native state-map data. -/
theorem rebaseTotal_map {A B : FixedTotal E names rep rep_eq kept R D} (H : A ⟶ B) :
    ((rebaseTotal E names rep rep_eq kept R e).map H).val =
      (rebaseTotalPoint E names rep rep_eq kept R e A).2.val.inv ≫ H.val ≫
        (rebaseTotalPoint E names rep rep_eq kept R e B).2.val.hom :=
  rfl

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
