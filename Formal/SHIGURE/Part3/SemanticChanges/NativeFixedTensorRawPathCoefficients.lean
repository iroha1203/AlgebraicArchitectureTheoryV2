import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPaths
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport

/-! # Native scalar transport of every fixed ordinary tensor path

## Implementation notes

Evaluate each primitive change in the original fixed total category, apply its
rooted coefficient functor, then recover the primitive record by the inverse
equivalence. This uses the original scalar extension and refixing on whole fixed
arrows. The same functor transports both endpoint isomorphisms of each path.
A direct definition on primitive maps would repeat both scalar extension and
refixing at the target shared datum.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- Use the target algebra of the structure map to evaluate and recover raw changes at the
transported shared datum in Theorems 7.6 and 7.7. -/
private abbrev coefficientTarget (S : Under R) := S.right

local notation "evaluation[" S "]" =>
  fixedRawChangeEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S)
local notation "evaluate[" S "]" => Equivalence.functor (evaluation[S])
local notation "evaluatePaths[" S "," n "]" =>
  Equivalence.functor (fixedRawPathsEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S) n)
local notation "coefficients" f => rootedTotalCoefficient E names rep rep_eq kept data f

/-- Apply the actual refixed coefficient functor to the whole original raw change and its comparisons. -/
def rootedRawChangeCoefficient {S T : Under R} (f : S ⟶ T) :
    FixedRawChangeGroupoid E names rep rep_eq kept S.right (rootedData data S) ⥤
      FixedRawChangeGroupoid E names rep rep_eq kept T.right (rootedData data T) :=
  (evaluate[S] ⋙ mapChanges (coefficients f)) ⋙ (evaluation[T]).inverse

/-- The image record has the actual refixed endpoints and the recovered raw H of its native map. -/
theorem rootedRawChangeCoefficient_rawHom {S T : Under R} (f : S ⟶ T)
    (X : FixedRawChangeGroupoid E names rep rep_eq kept S.right (rootedData data S)) :
    let H := (fixedRawArrowEquiv E names rep rep_eq kept S.right (rootedData data S) X).hom
    ((rootedRawChangeCoefficient E names rep rep_eq kept data f).obj X).rawHom =
      (fixedRawHomEquiv E names rep rep_eq kept T.right (rootedData data T) _ _).symm
        ((coefficients f).map H) := rfl

/-- Evaluation identifies this raw coefficient image with the entire ordinary fixed arrow. -/
def rootedRawChangeCoefficient_evaluation {S T : Under R} (f : S ⟶ T) :
    rootedRawChangeCoefficient E names rep rep_eq kept data f ⋙ evaluate[T] ≅
      evaluate[S] ⋙ mapChanges (coefficients f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (evaluation[T]).counitIso ≪≫
    Functor.rightUnitor _

/-- Apply the actual refixed coefficient change to every primitive edge and to both endpoint identifications. -/
def rootedRawPathCoefficient {S T : Under R} (f : S ⟶ T) (n : ℕ) :
    FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n ⥤
      FixedRawPaths E names rep rep_eq kept T.right (rootedData data T) n :=
  generalPathMap (evaluate[S]) (evaluate[T]) (coefficients f)
    (rootedRawChangeCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f) n

/-- At each edge, the target identification is the original image followed through the whole edge comparison. -/
theorem rootedRawPathCoefficient_targetIso {S T : Under R} (f : S ⟶ T) {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) (i : Fin n) :
    (((rootedRawPathCoefficient E names rep rep_eq kept data f n).obj X).targetIso i).hom =
      ((rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f).hom.app
        (X.edge i)).iso.hom.right ≫ (coefficients f).map (X.targetIso i).hom := rfl

/-- At each edge, the source identification uses the inverse of the same whole edge comparison. -/
theorem rootedRawPathCoefficient_sourceIso {S T : Under R} (f : S ⟶ T) {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) (i : Fin n) :
    (((rootedRawPathCoefficient E names rep rep_eq kept data f n).obj X).sourceIso i).hom =
      (coefficients f).map (X.sourceIso i).hom ≫
        ((rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f).inv.app
          (X.edge i)).iso.hom.left := rfl

/-- Reconstruction of every refixed raw chain compares with the same actual whole native nerve map. -/
def rootedRawPathCoefficient_evaluation {S T : Under R} (f : S ⟶ T) (n : ℕ) :
    rootedRawPathCoefficient E names rep rep_eq kept data f n ⋙ evaluatePaths[T, n] ≅
      evaluatePaths[S, n] ⋙ changeNerveMap (coefficients f) n := by
  rw [fixedRawPathsEquivalence_functor, fixedRawPathsEquivalence_functor]
  exact generalPathToChangeNerveNaturality (evaluate[S]) (evaluate[T]) (coefficients f)
    (rootedRawChangeCoefficient E names rep rep_eq kept data f)
    (rootedRawChangeCoefficient_evaluation E names rep rep_eq kept data f) n

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
