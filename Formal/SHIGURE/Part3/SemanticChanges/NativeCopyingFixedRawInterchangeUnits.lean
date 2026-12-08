import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeUnits
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNervePastingTransport

/-! # The existing mixed raw path comparison commutes with both original units -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout EvaluatedTransport

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}

/-- Interchanging an identity coefficient map agrees with its original coefficient units on both sides of any supported restriction. -/
theorem fixedCoefficientContextPaths_coefficientUnit
    {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    let L := fixedContextPaths D context data n
    Functor.isoWhiskerLeft L (fixedCoefficientPathsUnit D small data n) ≪≫ Functor.rightUnitor L =
      fixedCoefficientContextPaths D context (𝟙 R) (fixedCoefficientData_id data) n ≪≫
        (Functor.isoWhiskerRight (fixedCoefficientPathsUnit D large data n) L ≪≫ Functor.leftUnitor L) := by
  apply lift_interchange_right_unit
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D large data n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D small data n).functor)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context data) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D small (𝟙 R) (fixedCoefficientData_id data)) n)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D large (𝟙 R) (fixedCoefficientData_id data)) n)
    (fixedNerveAlongUnit D (fixedCoefficientUnit D small data) n)
    (fixedNerveAlongUnit D (fixedCoefficientUnit D large data) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D context (𝟙 R) (fixedCoefficientData_id data)) n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerLeft _
        (fixedNerveAlongUnit_transport D (fixedCoefficientUnit_transport D small data) n))
      (isoHomTransport_rightUnitor _)
  · exact isoHomTransport_trans
      (fixedNerveAlongInterchange_transport D
        (fixedCoefficientContext_transport D context (𝟙 R) (fixedCoefficientData_id data)) n)
      (isoHomTransport_trans
        (isoHomTransport_whiskerRight
          (fixedNerveAlongUnit_transport D (fixedCoefficientUnit_transport D large data) n) _)
        (isoHomTransport_leftUnitor _))

/-- Interchanging an identity declaration restriction agrees with its original context units on both sides of any coefficient map. -/
theorem fixedCoefficientContextPaths_contextUnit (names : SharedNames D U K) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (h : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    let L := fixedCoefficientPaths D names b h n
    Functor.isoWhiskerRight (fixedContextPathsUnit D names A n) L ≪≫ Functor.leftUnitor L =
      fixedCoefficientContextPaths D (FixedContextSupport.id D names) b h n ≪≫
        (Functor.isoWhiskerLeft L (fixedContextPathsUnit D names B n) ≪≫ Functor.rightUnitor L) := by
  apply lift_interchange_left_unit
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D names A n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (fixedRawPathsEquivalence D names B n).functor)
    (fixedPathsAlong_evaluation D (fixedCoefficientBetween D names b h) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.id D names) B) n)
    (fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.id D names) A) n)
    (fixedNerveAlongUnit D (fixedContextUnit D names B) n)
    (fixedNerveAlongUnit D (fixedContextUnit D names A) n)
    (fixedNerveAlongInterchange D (fixedCoefficientContext D (FixedContextSupport.id D names) b h) n)
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_whiskerRight
        (fixedNerveAlongUnit_transport D (fixedContextUnit_transport D names A) n) _)
      (isoHomTransport_leftUnitor _)
  · exact isoHomTransport_trans
      (fixedNerveAlongInterchange_transport D
        (fixedCoefficientContext_transport D (FixedContextSupport.id D names) b h) n)
      (isoHomTransport_trans
        (isoHomTransport_whiskerLeft _
          (fixedNerveAlongUnit_transport D (fixedContextUnit_transport D names B) n))
        (isoHomTransport_rightUnitor _))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
