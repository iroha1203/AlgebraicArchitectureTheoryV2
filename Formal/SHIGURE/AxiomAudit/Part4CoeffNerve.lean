import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveModuleExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveModules
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveSquare
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveTransport

/-! # Kernel audit for the coefficient axis of Definition 10.4 and Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4CoeffNerve

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CoeffPairs.Nerve.compare,
  SHIGURE.CoeffPairs.Nerve.compare_obj,
  SHIGURE.CoeffPairs.Nerve.compare_map,
  SHIGURE.CoeffPairs.Nerve.compare_edge,
  SHIGURE.CoeffPairs.Nerve.compare_isEquivalence,
  SHIGURE.CoeffPairs.Nerve.compare_fullyFaithful,
  SHIGURE.CoeffPairs.Nerve.Charts,
  SHIGURE.CoeffPairs.Nerve.Overlaps,
  SHIGURE.CoeffPairs.Nerve.source,
  SHIGURE.CoeffPairs.Nerve.target,
  SHIGURE.CoeffPairs.Nerve.Raw,
  SHIGURE.CoeffPairs.Nerve.edge,
  SHIGURE.CoeffPairs.Nerve.valid,
  SHIGURE.CoeffPairs.Nerve.pairs,
  SHIGURE.CoeffPairs.Nerve.pack,
  SHIGURE.CoeffPairs.Nerve.pairs_pack,
  SHIGURE.CoeffPairs.Nerve.pack_pairs,
  SHIGURE.CoeffPairs.Nerve.encode,
  SHIGURE.CoeffPairs.Nerve.encode_obj,
  SHIGURE.CoeffPairs.Nerve.encode_edge,
  SHIGURE.CoeffPairs.Nerve.encode_theta,
  SHIGURE.CoeffPairs.Nerve.encode_map,
  SHIGURE.CoeffPairs.Nerve.encode_theta_comm,
  SHIGURE.CoeffPairs.Nerve.fullyFaithfulEncode,
  SHIGURE.CoeffPairs.Nerve.preimage_app,
  SHIGURE.CoeffPairs.Nerve.encode_isEquivalence,
  SHIGURE.CoeffPairs.Nerve.Example.labels,
  SHIGURE.CoeffPairs.Nerve.Example.cover,
  SHIGURE.CoeffPairs.Nerve.Example.sample,
  SHIGURE.CoeffPairs.Nerve.Example.contrast,
  SHIGURE.CoeffPairs.Example.presentation,
  SHIGURE.CoeffPairs.Example.nerve_contrast,
  SHIGURE.CoeffPairs.Nerve.fppf,
  SHIGURE.CoeffPairs.Nerve.zariski,
  SHIGURE.CoeffPairs.Nerve.edge_naturality,
  SHIGURE.CoeffPairs.Nerve.pull_edge_naturality,
  SHIGURE.CoeffPairs.Nerve.transport
]

end SHIGURE.AxiomAudit.Part4CoeffNerve

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CoeffNerve
