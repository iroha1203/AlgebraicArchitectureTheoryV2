import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfPointwiseComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientUnits

/-! # The coefficient pseudofunctor on the rooted fixed tensor total category -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory CategoryTheory.Bicategory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k}

/-- Setup 7.1 for the ordinary tensor total category with fixed data. The theory
functor, shared declaration names, and support witnesses for the chosen
representative arrows are fixed inputs. The rooted extension of the original
datum determines the target fibers, with the native unit and compositor and
their coherence supplied by the preceding total-category comparisons. -/
def rootedTotalCoefficientPseudofunctor (data : TensorStructure R K) :
    Pseudofunctor (LocallyDiscrete (Under R)) Cat :=
  catPseudofunctorOfPointwiseComparisons
    (fun S : Under R => Cat.of (FixedTotal E names rep rep_eq kept S.right (rootedData data S)))
    (rootedTotalCoefficient E names rep rep_eq kept data)
    (rootedTotalCoefficientUnit E names rep rep_eq kept data)
    (rootedTotalCoefficientTower E names rep rep_eq kept data)
    (rootedTotalCoefficientTower_assoc E names rep rep_eq kept data)
    (rootedTotalCoefficientTower_leftUnit E names rep rep_eq kept data)
    (rootedTotalCoefficientTower_rightUnit E names rep rep_eq kept data)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
