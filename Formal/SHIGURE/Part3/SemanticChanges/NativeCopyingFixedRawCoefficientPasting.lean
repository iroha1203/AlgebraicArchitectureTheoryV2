import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNervePastingTransport

/-! # Mixed raw path transport commutes with the original coefficient compositor -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout EvaluatedTransport

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S T : Scheme.{u}ᵒᵖ}

/-- For every original raw path, interchanging a composite coefficient arrow agrees with
interchanging its two components, with the original endpoint and path comparisons intact. -/
theorem fixedCoefficientContextPaths_coefficientComposition
    {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large) (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B) (k : Copying.restrictStructure c.unop B = C) (n : ℕ) :
    let atA := fixedContextPaths D context A n
    let atB := fixedContextPaths D context B n
    let atC := fixedContextPaths D context C n
    let bSmall := fixedCoefficientPaths D small b h n
    let cSmall := fixedCoefficientPaths D small c k n
    let bLarge := fixedCoefficientPaths D large b h n
    let cLarge := fixedCoefficientPaths D large c k n
    (Functor.associator atA bSmall cSmall ≪≫
      (Functor.isoWhiskerLeft atA (fixedCoefficientPathsComposition D small b c h k n) ≪≫
        fixedCoefficientContextPaths D context (b ≫ c) (fixedCoefficientData_comp b c h k) n)) =
    (Functor.isoWhiskerRight (fixedCoefficientContextPaths D context b h n) cSmall ≪≫
      (Functor.associator bLarge atB cSmall ≪≫
        (Functor.isoWhiskerLeft bLarge (fixedCoefficientContextPaths D context c k n) ≪≫
          ((Functor.associator bLarge cLarge atC).symm ≪≫
            Functor.isoWhiskerRight (fixedCoefficientPathsComposition D large b c h k n) atC)))) := by
  apply lift_interchange_lower_first
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D large C n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small B n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small C n).functor)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context A) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context B) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context C) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D large b h) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D large c k) n)
    (fixedPathsAlong_evaluation D
      (fixedCoefficientBetween D large (b ≫ c) (fixedCoefficientData_comp b c h k)) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D small b h) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D small c k) n)
    (fixedPathsAlong_evaluation D
      (fixedCoefficientBetween D small (b ≫ c) (fixedCoefficientData_comp b c h k)) n)
    (fixedNerveAlongComposition D (fixedCoefficientComposition D large b c h k) n)
    (fixedNerveAlongComposition D (fixedCoefficientComposition D small b c h k) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D context b h) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D context c k) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D context (b ≫ c) (fixedCoefficientData_comp b c h k)) n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans
        (isoHomTransport_whiskerLeft _
          (fixedNerveAlongComposition_transport D (fixedCoefficientComposition_transport D small b c h k) n))
        (fixedNerveAlongInterchange_transport D (fixedCoefficientContext_transport D context (b ≫ c) _) n))
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerRight
        (fixedNerveAlongInterchange_transport D (fixedCoefficientContext_transport D context b h) n) _)
      (isoHomTransport_trans (isoHomTransport_associator _ _ _)
        (isoHomTransport_trans
          (isoHomTransport_whiskerLeft _
            (fixedNerveAlongInterchange_transport D (fixedCoefficientContext_transport D context c k) n))
          (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_associator _ _ _))
            (isoHomTransport_whiskerRight
              (fixedNerveAlongComposition_transport D (fixedCoefficientComposition_transport D large b c h k) n) _))))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
