import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteClosureDerivation
import Formal.SHIGURE.Part6.OccurrenceIdentity.RecordExamples
import Formal.SHIGURE.Part6.OccurrenceIdentity.EmptyOutput

/-! # Evaluating the finite closure and testing conflict endpoints (§17.1) -/

namespace SHIGURE.Occurrence

namespace RecordExamples

/-- With no request the three reflexive pairs suffice. -/
theorem compute_success :
    (enumeration false).diagnose.2 = none ∧ (enumeration false).pairs.length = 3 :=
  ⟨rfl, rfl⟩

/-- The request forces all nine pairs. The conflicting graph rows remain available. -/
theorem compute_failure :
    (enumeration true).diagnose.2 = some (.signed graph (row a a) (row c a)) ∧
    (enumeration true).pairs.length = 9 :=
  ⟨rfl, rfl⟩

/-- The query for an output identification is sensitive to the input request. -/
theorem compute_output :
    @decide _ ((enumeration true).decideClosure () a c) = true ∧
    @decide _ ((enumeration false).decideClosure () a c) = false :=
  ⟨rfl, rfl⟩

end RecordExamples

namespace EmptyOutput

/-- The same fixed sort accepts different values as a conflict endpoint and rejects
a repeated value, independently of whether the request equates them. -/
theorem fixed_endpoints :
    (Conflict.fixed (σ := sig) (E := carrier) false false true).Genuine (records true) ∧
    ¬ (Conflict.fixed (σ := sig) (E := carrier) false false false).Genuine (records true) :=
  ⟨⟨rfl, Bool.false_ne_true⟩, fun h => h.2 rfl⟩

end EmptyOutput
end SHIGURE.Occurrence
