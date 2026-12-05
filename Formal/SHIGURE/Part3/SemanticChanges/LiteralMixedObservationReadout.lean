import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedLawExamples

/-! # The generated observation Law in the original observed-model encoder

The independent endpoint observations are encoded by the existing
`ObservedModel.extendStructure` operation at `.inr ()`. Their sixth
preservation equation is exactly the actual generated total-observation Law.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedObservationReadout

open LiteralMixedPartialExamples

/-- Encoder API: the source's added total operation reads its original observation. -/
theorem source_encoded_readout (x : Bool × Bool) :
    sourceObserved.extendStructure.total (.inr ()) (Assignment.cons x Assignment.empty) =
      sourceObserved.observe () x :=
  ObservedModel.extendStructure_observe sourceObserved () x

/-- Encoder API: every independent target's added operation reads its original observation. -/
theorem target_encoded_readout (domain value : Bool) (observe : Bool → Bool) (x : Bool) :
    (targetObserved domain value observe).extendStructure.total (.inr ())
        (Assignment.cons x Assignment.empty) =
      (targetObserved domain value observe).observe () x :=
  ObservedModel.extendStructure_observe (targetObserved domain value observe) () x

/-- Construction 7.5's actual sixth Law is the equation between the two existing encoders.
The target domain, partial value and observation are independent endpoint inputs. -/
theorem observationLaw_holds_iff_encoded (domain value : Bool) (observe : Bool → Bool) :
    (LiteralMixedLawExamples.generatedLaw (.total .observe)).Holds (mixed domain value observe) ↔
      ∀ x : Bool × Bool,
        (targetObserved domain value observe).extendStructure.total (.inr ())
            (Assignment.cons (projection true x) Assignment.empty) =
          sourceObserved.extendStructure.total (.inr ()) (Assignment.cons x Assignment.empty) := by
  rw [LiteralMixedLawExamples.observationLaw_holds_iff domain value observe]
  exact forall_congr' fun x => by
    rw [target_encoded_readout, source_encoded_readout]

/-- Encoder normalization API: the sixth equation is the independently specified Bool readout. -/
theorem encoded_observation_eq_iff (domain value : Bool) (observe : Bool → Bool) (x : Bool × Bool) :
    ((targetObserved domain value observe).extendStructure.total (.inr ())
        (Assignment.cons (projection true x) Assignment.empty) =
      sourceObserved.extendStructure.total (.inr ()) (Assignment.cons x Assignment.empty)) ↔
        observe x.1 = x.1 := by
  simp only [target_encoded_observation, source_encoded_observation]
  rfl

end SHIGURE.SemanticChanges.LiteralMixedObservationReadout
