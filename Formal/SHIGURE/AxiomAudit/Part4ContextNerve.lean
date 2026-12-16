import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveData
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveFields
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveLawExample
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveSupported
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveTransport

/-! # Kernel audit for the context axis of Definition 10.4 and Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4ContextNerve

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Inclusion.Nerve.compare,
  SHIGURE.Inclusion.Nerve.compare_obj,
  SHIGURE.Inclusion.Nerve.compare_edge,
  SHIGURE.Inclusion.Nerve.compare_map,
  SHIGURE.Inclusion.Nerve.compare_isEquivalence,
  SHIGURE.Inclusion.Nerve.compare_fullyFaithful,
  SHIGURE.Inclusion.Nerve.Charts,
  SHIGURE.Inclusion.Nerve.Overlaps,
  SHIGURE.Inclusion.Nerve.source,
  SHIGURE.Inclusion.Nerve.target,
  SHIGURE.Inclusion.Nerve.Raw,
  SHIGURE.Inclusion.Nerve.edge,
  SHIGURE.Inclusion.Nerve.valid,
  SHIGURE.Inclusion.Nerve.pairs,
  SHIGURE.Inclusion.Nerve.pack,
  SHIGURE.Inclusion.Nerve.pairs_pack,
  SHIGURE.Inclusion.Nerve.pack_pairs,
  SHIGURE.Inclusion.Nerve.encode,
  SHIGURE.Inclusion.Nerve.encode_obj,
  SHIGURE.Inclusion.Nerve.encode_edge,
  SHIGURE.Inclusion.Nerve.encode_map,
  SHIGURE.Inclusion.Nerve.fullyFaithfulEncode,
  SHIGURE.Inclusion.Nerve.preimage_app,
  SHIGURE.Inclusion.Nerve.encode_obj_extend,
  SHIGURE.Inclusion.Nerve.encode_isEquivalence,
  SHIGURE.Inclusion.Nerve.Example.localModels,
  SHIGURE.Inclusion.Nerve.Example.broken,
  SHIGURE.Inclusion.Nerve.Example.self,
  SHIGURE.Inclusion.Nerve.Example.fails,
  SHIGURE.Inclusion.Nerve.Example.passes,
  SHIGURE.Inclusion.Nerve.fields,
  SHIGURE.Inclusion.Nerve.fields_edge,
  SHIGURE.Inclusion.Nerve.fields_map,
  SHIGURE.Inclusion.Nerve.fields_equiv,
  SHIGURE.TensorSupport.Example.nerve_contrast,
  SHIGURE.Inclusion.Nerve.supported,
  SHIGURE.Inclusion.Nerve.supported_of_iso,
  SHIGURE.Inclusion.Nerve.supported_iff,
  SHIGURE.Inclusion.Nerve.supportedEncode,
  SHIGURE.Inclusion.Nerve.supportedEncode_equiv,
  SHIGURE.Inclusion.Nerve.supportedComparison,
  SHIGURE.Inclusion.Nerve.supportedComparison_map,
  SHIGURE.Inclusion.Nerve.supportedComparison_equiv,
  SHIGURE.Inclusion.Nerve.edge_naturality,
  SHIGURE.Inclusion.Nerve.pull_edge_naturality,
  SHIGURE.Inclusion.Nerve.transport
]

end SHIGURE.AxiomAudit.Part4ContextNerve

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ContextNerve
