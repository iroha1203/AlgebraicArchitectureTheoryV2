import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveData
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveTransport

/-! # Kernel audit for relative sheaf coefficients in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4SheafNerve

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafCover.Nerve.compare,
  SHIGURE.SheafCover.Nerve.compare_obj,
  SHIGURE.SheafCover.Nerve.compare_map,
  SHIGURE.SheafCover.Nerve.compare_apply,
  SHIGURE.SheafCover.Nerve.compare_isEquivalence,
  SHIGURE.SheafCover.Nerve.compare_fullyFaithful,
  SHIGURE.SheafCover.Nerve.Charts,
  SHIGURE.SheafCover.Nerve.Overlaps,
  SHIGURE.SheafCover.Nerve.source,
  SHIGURE.SheafCover.Nerve.target,
  SHIGURE.SheafCover.Nerve.Raw,
  SHIGURE.SheafCover.Nerve.charts,
  SHIGURE.SheafCover.Nerve.valid,
  SHIGURE.SheafCover.Nerve.unpack,
  SHIGURE.SheafCover.Nerve.pack,
  SHIGURE.SheafCover.Nerve.unpack_pack,
  SHIGURE.SheafCover.Nerve.pack_unpack,
  SHIGURE.SheafCover.Nerve.arrow,
  SHIGURE.SheafCover.Nerve.encode,
  SHIGURE.SheafCover.Nerve.encode_obj,
  SHIGURE.SheafCover.Nerve.encode_edge,
  SHIGURE.SheafCover.Nerve.encode_map,
  SHIGURE.SheafCover.Nerve.fullyFaithfulEncode,
  SHIGURE.SheafCover.Nerve.preimage_app,
  SHIGURE.SheafCover.Nerve.encode_isEquivalence,
  SHIGURE.SheafCover.Example.flipLabels,
  SHIGURE.SheafCover.Example.flip_twice,
  SHIGURE.SheafCover.Example.flipped,
  SHIGURE.SheafCover.Example.unit_contrast,
  SHIGURE.SheafCover.Nerve.transport
]

end SHIGURE.AxiomAudit.Part4SheafNerve

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafNerve
