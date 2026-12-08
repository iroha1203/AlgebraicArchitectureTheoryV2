import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfIsomorphismComparisons

/-! # The actual ordinary raw path coefficient pseudofunctor in every degree -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory CategoryTheory.Bicategory

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

variable (n : ℕ)

/-- Actual fixed raw paths with the original coefficient action, evaluated
unit and compositor, and the reflected triangle and associativity laws. -/
def rootedRawPathCoefficientPseudofunctor : Pseudofunctor (LocallyDiscrete (Under R)) Cat :=
  catPseudofunctorOfIsomorphismComparisons
    (fun S : Under R => Cat.of (FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n))
    (fun f => rootedRawPathCoefficient E names rep rep_eq kept data f n)
    (fun S => rootedRawPathCoefficientUnit E names rep rep_eq kept data S n)
    (fun f g => rootedRawPathCoefficientTower E names rep rep_eq kept data f g n)
    (rootedRawPathCoefficientTower_assoc E names rep rep_eq kept data n)
    (rootedRawPathCoefficientTower_left_unit E names rep rep_eq kept data n)
    (rootedRawPathCoefficientTower_right_unit E names rep rep_eq kept data n)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
