import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalEquiv
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalFace
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalPadding
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalSolutions

/-! # Kernel audit for the local coordinates of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionLocal

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.parameter,
  SHIGURE.Ariadne.Subdivision.Factor.parameter_full,
  SHIGURE.Ariadne.Subdivision.Factor.parameter_zero,
  SHIGURE.Ariadne.Subdivision.Factor.firstLocal,
  SHIGURE.Ariadne.Subdivision.Factor.foldLocal,
  SHIGURE.Ariadne.Subdivision.Factor.unfoldLocal,
  SHIGURE.Ariadne.Subdivision.Factor.unfold_fold,
  SHIGURE.Ariadne.Subdivision.Factor.fold_unfold,
  SHIGURE.Ariadne.Subdivision.Factor.localEdges,
  SHIGURE.Ariadne.Subdivision.Factor.unfold_first,
  SHIGURE.Ariadne.Subdivision.Factor.unfold_second,
  SHIGURE.Ariadne.Subdivision.local_parameter,
  SHIGURE.Ariadne.Subdivision.Factor.fold_equation,
  SHIGURE.Ariadne.Subdivision.Factor.localFaces,
  SHIGURE.Ariadne.Subdivision.Factor.fold_d1,
  SHIGURE.Ariadne.Subdivision.Factor.local_equation,
  SHIGURE.Ariadne.Subdivision.Factor.localFiber,
  SHIGURE.Ariadne.Subdivision.Factor.extend_fold,
  SHIGURE.Ariadne.Subdivision.Factor.extend_unfold,
  SHIGURE.Ariadne.Subdivision.Factor.localSolutions,
  SHIGURE.Ariadne.Subdivision.Factor.localRepairs,
  SHIGURE.Ariadne.Subdivision.Factor.fold_keep
]

end SHIGURE.AxiomAudit.Part4SubdivisionLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionLocal
