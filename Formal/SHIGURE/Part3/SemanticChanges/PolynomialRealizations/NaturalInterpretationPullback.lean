import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels
import Formal.SHIGURE.Part1.Pullback

/-! # General interpretation pullback of independent natural models

The operations are read from the actual Part I model pullback on every
coefficient algebra. Its native model arrows supply their naturality,
and the same pulled model supplies every original source Law.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Read the original native pullback operations on every algebra, retaining all typed positions. -/
def NaturalModel.interpretationStructure (i : Interpretation S T)
    (A : NaturalModel R T rank) : NaturalStructure R S.signature (rank ∘ i.onSort) where
  total f :=
    { app := fun U _ _ x j => (i.pullback.obj (A.evaluate U)).obj.total f
        ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm x) j.down
      naturality := fun φ x j => by
        have h := (i.pullback.map (A.map φ)).hom.total_comm f
          ((assignmentCoordinatesEquiv (rank ∘ i.onSort) _ _).symm x)
        exact congrFun h j.down }
  quantity q :=
    { app := fun U _ _ x j => (i.pullback.obj (A.evaluate U)).obj.quantity q
        ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm x) j.down
      naturality := fun φ x j => by
        have h := (i.pullback.map (A.map φ)).hom.quantity_comm q
          ((assignmentCoordinatesEquiv (rank ∘ i.onSort) _ _).symm x)
        exact congrFun h j.down }

/-- The entire natural structure evaluates to the actual original Part I pullback structure. -/
theorem NaturalModel.interpretationStructure_toStructure (i : Interpretation S T)
    (A : NaturalModel R T rank) (U : Type u) [CommRing U] [Algebra R U] :
    (A.interpretationStructure i).toStructure U = (i.pullback.obj (A.evaluate U)).obj := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f xs j
    change (i.pullback.obj (A.evaluate U)).obj.total f
      ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ i.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs j
    change (i.pullback.obj (A.evaluate U)).obj.quantity q
      ((assignmentCoordinatesEquiv (rank ∘ i.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ i.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]

/-- General typed translations preserve all source Laws by the original native model pullback. -/
def NaturalModel.interpretationPullback (i : Interpretation S T)
    (A : NaturalModel R T rank) : NaturalModel R S (rank ∘ i.onSort) :=
  ⟨A.interpretationStructure i, fun U _ _ => by
    rw [A.interpretationStructure_toStructure i U]
    exact (i.pullback.obj (A.evaluate U)).property⟩

/-- Evaluation recovers the whole pulled model, including its original Law proofs. -/
theorem NaturalModel.interpretationPullback_evaluate (i : Interpretation S T)
    (A : NaturalModel R T rank) (U : Type u) [CommRing U] [Algebra R U] :
    (A.interpretationPullback i).evaluate U = i.pullback.obj (A.evaluate U) := by
  apply ObjectProperty.FullSubcategory.ext
  exact A.interpretationStructure_toStructure i U

end SHIGURE.PolynomialRealizations
