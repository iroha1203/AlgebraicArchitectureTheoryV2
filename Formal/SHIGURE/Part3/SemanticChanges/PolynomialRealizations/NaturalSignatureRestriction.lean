import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalStructures
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction

/-! # Natural polynomial structures restricted along actual typed names

The fixed-data construction in Proposition 7.9 uses the literal Part I
reduct, with all argument positions and arity transports. Naturality comes
from the existing native restriction of structure maps, so no independent
interpretation of the selected primitive operations is introduced.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {S T : Signature.{u}}
  [IsEmpty T.Rel] [IsEmpty T.Partial] {rank : T.SortType → ℕ}

/-- Restrict independent natural primitives by evaluating the actual Part I reduct. -/
def NaturalStructure.restrict (A : NaturalStructure R T rank) (names : SignatureNames S T) :
    NaturalStructure R S (rank ∘ names.onSort) where
  total f :=
    { app := fun U _ _ x j => (names.restrict (A.toStructure U)).total f
        ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm x) j.down
      naturality := fun φ x j => by
        have h := (Copying.restrictNativeMap names (A.structureMap φ)).total_comm f
          ((assignmentCoordinatesEquiv (rank ∘ names.onSort) _ _).symm x)
        exact congrFun h j.down }
  quantity q :=
    { app := fun U _ _ x j => (names.restrict (A.toStructure U)).quantity q
        ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm x) j.down
      naturality := fun φ x j => by
        have h := (Copying.restrictNativeMap names (A.structureMap φ)).quantity_comm q
          ((assignmentCoordinatesEquiv (rank ∘ names.onSort) _ _).symm x)
        exact congrFun h j.down }

variable [IsEmpty S.Rel] [IsEmpty S.Partial]

/-- On every coefficient algebra the natural restriction is the actual named reduct. -/
theorem NaturalStructure.toStructure_restrict (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (U : Type u) [CommRing U] [Algebra R U] :
    (A.restrict names).toStructure U = names.restrict (A.toStructure U) := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f xs j
    change (names.restrict (A.toStructure U)).total f
      ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ names.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs j
    change (names.restrict (A.toStructure U)).quantity q
      ((assignmentCoordinatesEquiv (rank ∘ names.onSort) U _).symm
        (assignmentCoordinatesEquiv (rank ∘ names.onSort) U _ xs)) j = _
    rw [Equiv.symm_apply_apply]

/-- Restriction keeps each original selected carrier without choosing an isomorphism. -/
theorem NaturalStructure.restrict_carrier (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (U : Type u) [CommRing U] [Algebra R U] (s : S.SortType) :
    ((A.restrict names).toStructure U).carrier s = (A.toStructure U).carrier (names.onSort s) := rfl

end SHIGURE.PolynomialRealizations
