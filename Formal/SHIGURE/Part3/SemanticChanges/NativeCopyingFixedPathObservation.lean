import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedObservation
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawPaths

/-! # The designated observation of original fixed Copying changes -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory DeclarationContext
open NativeSetFixedTheory (DesignatedObservation ObservationSort)

variable {J : Type j} [Category.{h} J] {D : ChosenInterpretations.{u} J}
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  {names : SharedNames D U K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)} {r : K.SortType}

/-- The original selected theory with its original included fixed vocabulary. -/
abbrev observationTheory (names : SharedNames D U K) (a : J) : ClosedFixedTheory K :=
  ⟨Selected.theory (U.val a), names a⟩

/-- A designation at each original index, compatible with the actual
interpretations of the allowed shared-name theory arrows. -/
structure FixedObservationFamily (names : SharedNames D U K) (r : K.SortType) where
  observation : ∀ a, DesignatedObservation (observationTheory names a) r
  compatible : ∀ {a b} (f : a ⟶ b), SharedTheoryArrow D names f →
    (observation a).CopyingCompatible (observation b)
      (U.property.representative f).restrictedInterpretation

/-- Construction 7.5's sixth equation on the actual native state map
and the two independently given fixed models. -/
def FixedObservationEquation {P Q : ClosedFixedTheory K}
    {i : Interpretation P.theory Q.theory}
    (o : DesignatedObservation P r) (p : DesignatedObservation Q r)
    (A : FixedCopyingModel P.names data) (B : FixedCopyingModel Q.names data)
    (state : i.onSort (o.names.onSort ObservationSort.state) =
      p.names.onSort ObservationSort.state)
    (H : A.model ⟶ (pullback i R.unop).obj B.model) : Prop :=
  ∀ (V : (Over R.unop)ᵒᵖ)
    (x : (A.model.obj.carrier (o.names.onSort ObservationSort.state)).val.obj V),
    p.readCopying B V (o.copyingTargetState p B state V
      ((H.hom.onSort (o.names.onSort ObservationSort.state)).val.app V x)) =
      o.readCopying A V x

namespace FixedRawChange

/-- The sixth equation reads the very same H as `totalHom_onSort`. The
semantic evaluation assumption is Setting 7.1's actual pullback equation. -/
theorem observe_of_evaluation (X : FixedRawChange D names data)
    {o : DesignatedObservation (observationTheory names X.source) r}
    {p : DesignatedObservation (observationTheory names X.target) r}
    {state : (U.property.representative X.theoryArrow).restrictedInterpretation.onSort
      (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state}
    (evaluates : o.CopyingEvaluationCompatible p
      (U.property.representative X.theoryArrow).restrictedInterpretation data state) :
    FixedObservationEquation o p X.sourceModel X.targetModel state X.totalHom.fiber := by
  intro V x
  rw [X.totalHom_onSort]
  exact DesignatedObservation.readCopying_fixedPrimitive_of_evaluation
    (A := X.sourceModel) (B := X.targetModel) evaluates X.comparison V x

/-- A quotient-compatible designation gives the sixth equation on every
original raw change, including noninvertible horizontal arrows. -/
theorem observe (X : FixedRawChange D names data) (O : FixedObservationFamily names r) :
    FixedObservationEquation (O.observation X.source) (O.observation X.target)
      X.sourceModel X.targetModel
      (DesignatedObservation.copyingState_eq (O.compatible X.theoryArrow X.shared))
      X.totalHom.fiber :=
  X.observe_of_evaluation
    (DesignatedObservation.copyingEvaluation_of_compatible
      (O.compatible X.theoryArrow X.shared) data)

end FixedRawChange

namespace FixedArrow

/-- Every original fixed total arrow satisfies the sixth equation on its whole
native H under the Setting 7.1 observation evaluation. -/
theorem observe_of_evaluation (A : FixedArrow D names data)
    {o : DesignatedObservation (observationTheory names A.arrow.left.base) r}
    {p : DesignatedObservation (observationTheory names A.arrow.right.base) r}
    {state : (U.property.representative A.arrow.hom.base).restrictedInterpretation.onSort
      (o.names.onSort ObservationSort.state) = p.names.onSort ObservationSort.state}
    (evaluates : o.CopyingEvaluationCompatible p
      (U.property.representative A.arrow.hom.base).restrictedInterpretation data state) :
    FixedObservationEquation o p A.sourceModel A.targetModel state A.arrow.hom.fiber := by
  intro V x
  exact DesignatedObservation.readCopying_fixedHom_of_evaluation
    (A := A.sourceModel) (B := A.targetModel) (fixedB := A.pulledTarget.fixed)
    evaluates A.fixedState V x

/-- In a coherent designation the same equation holds on every fixed arrow,
including the horizontal and vertical sides of a comparison square. -/
theorem observe (A : FixedArrow D names data) (O : FixedObservationFamily names r) :
    FixedObservationEquation (O.observation A.arrow.left.base) (O.observation A.arrow.right.base)
      A.sourceModel A.targetModel
      (DesignatedObservation.copyingState_eq (O.compatible A.arrow.hom.base A.fixed.1))
      A.arrow.hom.fiber :=
  A.observe_of_evaluation
    (DesignatedObservation.copyingEvaluation_of_compatible
      (O.compatible A.arrow.hom.base A.fixed.1) data)

end FixedArrow

/-- Read an arbitrary native fixed total Hom, including any component of an
original comparison or the long edge of a fixed simplex. -/
def fixedArrowOfHom {A B : FixedTotal D names data} (f : A ⟶ B) : FixedArrow D names data :=
  ⟨Arrow.mk ((FixedTotal.forget D names data).map f), A.property, B.property, FixedTotal.fixed f⟩

/-- Every edge of every original raw path has the sixth equation on its
original H and at the designations of that H's own endpoint indices. -/
theorem fixedRawPath_observeEdge (O : FixedObservationFamily names r) {n : ℕ}
    (P : FixedRawPaths D names data n) (k : Fin n) :
    let X : FixedRawChange D names data := P.edge k
    FixedObservationEquation (O.observation X.source) (O.observation X.target)
      X.sourceModel X.targetModel
      (DesignatedObservation.copyingState_eq (O.compatible X.theoryArrow X.shared))
      X.totalHom.fiber :=
  FixedRawChange.observe (P.edge k) O

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
