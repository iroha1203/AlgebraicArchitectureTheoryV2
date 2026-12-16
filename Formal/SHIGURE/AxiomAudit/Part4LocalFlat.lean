import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatExample
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatMaps
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatUnit
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatUniversal

/-! # Kernel audit for linear conditions of Definition 10.7 -/

namespace SHIGURE.AxiomAudit.Part4LocalFlat

/-- The Section 10.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LocalFlat.split,
  SHIGURE.LocalFlat.flat,
  SHIGURE.LocalFlat.detect,
  SHIGURE.LocalFlat.Example.twice,
  SHIGURE.LocalFlat.Example.split_mod_two,
  SHIGURE.LocalFlat.baseChange_surjective,
  SHIGURE.LocalFlat.baseChange_bijective,
  SHIGURE.LocalFlat.baseChange_eq,
  SHIGURE.LocalFlat.baseChange_eq_iff,
  SHIGURE.LocalFlat.isUnit_iff_quotient_subsingleton,
  SHIGURE.LocalFlat.isUnit_map,
  SHIGURE.LocalFlat.quotient_subsingleton_iff,
  SHIGURE.LocalFlat.isUnit_map_iff,
  SHIGURE.LocalFlat.tower,
  SHIGURE.LocalFlat.universal,
  SHIGURE.LocalFlat.universal_iff
]

end SHIGURE.AxiomAudit.Part4LocalFlat

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LocalFlat
