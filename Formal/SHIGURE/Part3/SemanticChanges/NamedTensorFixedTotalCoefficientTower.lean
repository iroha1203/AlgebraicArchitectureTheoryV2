import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerComponent
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTowerInclusion

/-! # The natural coefficient compositor on the rooted fixed tensor total category -/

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

/-- The grounded total compositor is natural for all original total maps. -/
def rootedTotalCoefficientTower {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    rootedTotalCoefficient E names rep rep_eq kept data f ⋙
      rootedTotalCoefficient E names rep rep_eq kept data g ≅
    rootedTotalCoefficient E names rep rep_eq kept data (f ≫ g) := by
  refine NatIso.ofComponents
    (rootedTotalCoefficientTowerComponent E names rep rep_eq kept data f g) ?_
  intro A B H
  exact Subtype.ext ((rootedTotalCoefficientTowerInclusion E names rep rep_eq kept data f g).hom.naturality H)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
