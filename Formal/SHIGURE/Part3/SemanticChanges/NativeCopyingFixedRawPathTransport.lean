import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegalTransport

/-! # One-step transport of all original fixed Copying paths -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory SHIGURE.ConstrainedChanges

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {newData : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- The actual native functor transports each original vertex, fixed
primitive edge and its intermediate identification. -/
def fixedPathsAlong (L : FixedTotal D small data ⥤ FixedTotal D large newData) (n : ℕ) :
    FixedRawPaths D small data n ⥤ FixedRawPaths D large newData n :=
  generalPathMap (fixedRawEvaluation D small data) (fixedRawEvaluation D large newData) L
    (fixedRawMapAlong D L) (fixedRawMapAlong_evaluation D L) n

/-- Evaluate the transported original path through the actual nerve map,
on every original edge and whole comparison in every degree. -/
def fixedPathsAlong_evaluation (L : FixedTotal D small data ⥤ FixedTotal D large newData) (n : ℕ) :
    fixedPathsAlong D L n ⋙ (fixedRawPathsEquivalence D large newData n).functor ≅
      (fixedRawPathsEquivalence D small data n).functor ⋙ changeNerveMap L n := by
  rw [fixedRawPathsEquivalence_functor, fixedRawPathsEquivalence_functor]
  exact generalPathToChangeNerveNaturality (fixedRawEvaluation D small data)
    (fixedRawEvaluation D large newData) L (fixedRawMapAlong D L) (fixedRawMapAlong_evaluation D L) n

/-- Every simplex operation commutes with the whole actual native map. -/
theorem fixedNerveAlong_simplex (L : FixedTotal D small data ⥤ FixedTotal D large newData)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    changeNerveMap L n.len ⋙ changeNerveSimplexMap (FixedTotal D large newData) θ =
      changeNerveSimplexMap (FixedTotal D small data) θ ⋙ changeNerveMap L m.len :=
  changeNerveMap_simplex L θ

/-- Transport of the selected intermediate identification in the actual Segal comparison. -/
def fixedNerveAlong_segal (L : FixedTotal D small data ⥤ FixedTotal D large newData) (n : ℕ) :
    changeNerveMap L (n + 2) ⋙ (changeNerveSegalStep (FixedTotal D large newData) n).functor ≅
      (changeNerveSegalStep (FixedTotal D small data) n).functor ⋙ changeNervePairMap L n :=
  changeNerveSegalStep_naturality L n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
