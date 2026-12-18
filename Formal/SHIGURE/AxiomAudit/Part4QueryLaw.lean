import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryAlong
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryDecode
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFacts
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFactsTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFixed
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryInput
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryLaw
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryLawTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryModel
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryRaw
import Formal.SHIGURE.Part4.FragmentsGlobalization.QuerySemantics
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.QuerySupport
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryWitness

/-! # Kernel audit for query records and Law satisfaction in Section 13.1 -/

namespace SHIGURE.AxiomAudit.Part4QueryLaw

/-- The Section 13.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Queries.common,
  SHIGURE.Queries.decode,
  SHIGURE.Queries.read_decode,
  SHIGURE.Queries.decode_read,
  SHIGURE.Queries.Facts,
  SHIGURE.Queries.atom,
  SHIGURE.Queries.verified,
  SHIGURE.Queries.supplied,
  SHIGURE.Queries.all,
  SHIGURE.Queries.Test.definedAt,
  SHIGURE.Queries.Test.witness,
  SHIGURE.Queries.Test.supplied_contrast,
  SHIGURE.Queries.realization_iff,
  SHIGURE.Queries.realize,
  SHIGURE.Queries.realize_at,
  SHIGURE.Queries.realize_unique,
  SHIGURE.Queries.Input,
  SHIGURE.Queries.Answer,
  SHIGURE.Queries.Table,
  SHIGURE.Queries.read,
  SHIGURE.Queries.merged_iff,
  SHIGURE.Queries.law_iff,
  SHIGURE.Queries.Test.needed,
  SHIGURE.Queries.Test.holds_some,
  SHIGURE.Queries.Sheet,
  SHIGURE.Queries.merge,
  SHIGURE.Queries.merge_at,
  SHIGURE.Queries.determined,
  SHIGURE.Queries.modelOfTests,
  SHIGURE.Queries.Test.sig,
  SHIGURE.Queries.Test.model,
  SHIGURE.Queries.Test.probe,
  SHIGURE.Queries.Test.contrast,
  SHIGURE.Queries.read_raw_total,
  SHIGURE.Queries.read_raw_quantity,
  SHIGURE.Queries.read_raw_partial_eq_some_iff,
  SHIGURE.Queries.read_raw_partial_eq_none_iff,
  SHIGURE.Queries.read_both_domain_true_iff,
  SHIGURE.Queries.read_both_relation_true_iff,
  SHIGURE.Queries.read_both_relation_false_iff,
  SHIGURE.Queries.atom_iff,
  SHIGURE.Queries.verified_iff,
  SHIGURE.Queries.later,
  SHIGURE.Queries.at_stage,
  SHIGURE.Queries.from_stage,
  SHIGURE.Queries.Keeps,
  SHIGURE.Queries.atom_support,
  SHIGURE.Queries.finite_witness
]

end SHIGURE.AxiomAudit.Part4QueryLaw

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4QueryLaw
