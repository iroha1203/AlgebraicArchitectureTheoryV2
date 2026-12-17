import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeCone
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeContract
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDecomposition
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDisk
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeLift
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeRetract
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeSquares
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeTerms

/-! # Kernel audit for the complex splitting of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionNative

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.fst,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.snd,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.inl,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.inr,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.bicone,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.total,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.bilimit,
  SHIGURE.Ariadne.Subdivision.Split.contractComponent,
  SHIGURE.Ariadne.Subdivision.Split.contract,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates,
  SHIGURE.Ariadne.Subdivision.Split.assemble,
  SHIGURE.Ariadne.Subdivision.Factor.directSum,
  SHIGURE.Ariadne.Subdivision.Factor.deformation,
  SHIGURE.Ariadne.Subdivision.Factor.cohomology,
  SHIGURE.Ariadne.Subdivision.Split.term,
  SHIGURE.Ariadne.Subdivision.Split.arrow,
  SHIGURE.Ariadne.Subdivision.Split.disk,
  SHIGURE.Ariadne.Subdivision.Split.disk_d,
  SHIGURE.Ariadne.Subdivision.Split.disk_nonzero,
  SHIGURE.Ariadne.Subdivision.Split.liftPair,
  SHIGURE.Ariadne.Subdivision.Split.liftSingle,
  SHIGURE.Ariadne.Subdivision.Split.Coordinates.retract,
  SHIGURE.Ariadne.Subdivision.Factor.coordinates,
  SHIGURE.Ariadne.Subdivision.Factor.readTerm
]

end SHIGURE.AxiomAudit.Part4SubdivisionNative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionNative
