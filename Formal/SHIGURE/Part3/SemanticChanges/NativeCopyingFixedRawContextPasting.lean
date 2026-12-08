import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNervePastingTransport

/-! # Mixed raw path transport commutes with the original context compositor -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout EvaluatedTransport

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}

/-- For every original raw path, interchanging a composite declaration restriction agrees
with interchanging its two restrictions, with the original whole comparisons intact. -/
theorem fixedCoefficientContextPaths_contextComposition
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle)
    (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (h : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    let firstA := fixedContextPaths D first A n
    let firstB := fixedContextPaths D first B n
    let secondA := fixedContextPaths D second A n
    let secondB := fixedContextPaths D second B n
    let bSmall := fixedCoefficientPaths D small b h n
    let bMiddle := fixedCoefficientPaths D middle b h n
    let bLarge := fixedCoefficientPaths D large b h n
    (Functor.isoWhiskerRight (fixedContextPathsComposition D first second A n) bSmall ≪≫
      fixedCoefficientContextPaths D (FixedContextSupport.comp D first second) b h n) =
    (Functor.associator firstA secondA bSmall ≪≫
      (Functor.isoWhiskerLeft firstA (fixedCoefficientContextPaths D second b h n) ≪≫
        ((Functor.associator firstA bMiddle secondB).symm ≪≫
          (Functor.isoWhiskerRight (fixedCoefficientContextPaths D first b h n) secondB ≪≫
            (Functor.associator bLarge firstB secondB ≪≫
              Functor.isoWhiskerLeft bLarge (fixedContextPathsComposition D first second B n)))))) := by
  apply lift_interchange_upper_first
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small A n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D middle B n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small B n).functor)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D large b h) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D middle b h) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D small b h) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D first A) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D second A) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.comp D first second) A) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D first B) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D second B) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.comp D first second) B) n)
    (fixedNerveAlongComposition D (fixedContextComposition D first second A) n)
    (fixedNerveAlongComposition D (fixedContextComposition D first second B) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D first b h) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D second b h) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D (FixedContextSupport.comp D first second) b h) n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerRight
        (fixedNerveAlongComposition_transport D (fixedContextComposition_transport D first second A) n) _)
      (fixedNerveAlongInterchange_transport D
        (fixedCoefficientContext_transport D (FixedContextSupport.comp D first second) b h) n)
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans
        (isoHomTransport_whiskerLeft _
          (fixedNerveAlongInterchange_transport D (fixedCoefficientContext_transport D second b h) n))
        (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_associator _ _ _))
          (isoHomTransport_trans
            (isoHomTransport_whiskerRight
              (fixedNerveAlongInterchange_transport D (fixedCoefficientContext_transport D first b h) n) _)
            (isoHomTransport_trans (isoHomTransport_associator _ _ _)
              (isoHomTransport_whiskerLeft _
                (fixedNerveAlongComposition_transport D (fixedContextComposition_transport D first second B) n))))))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
