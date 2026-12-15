import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeBack
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeCompare
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeConstant
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeFront
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeGrid
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeReturn
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeStandard

/-! # Kernel audit for the absolute comparison in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Bridge

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Bridge.standard,
  SHIGURE.Transitivity.Bridge.back,
  SHIGURE.Transitivity.Bridge.back_v,
  SHIGURE.Transitivity.Bridge.back_h,
  SHIGURE.Transitivity.Bridge.toStandard,
  SHIGURE.Transitivity.Bridge.toStandard_apply,
  SHIGURE.Transitivity.Bridge.toStandard_natural,
  SHIGURE.Transitivity.Bridge.fixed,
  SHIGURE.Transitivity.Bridge.fixed_app,
  SHIGURE.Transitivity.Bridge.fixed_quasiIso,
  SHIGURE.Transitivity.Bridge.compare,
  SHIGURE.Transitivity.Bridge.compare_quasiIso,
  SHIGURE.Transitivity.Bridge.collapse,
  SHIGURE.Transitivity.Bridge.collapse_quasiIso,
  SHIGURE.Transitivity.Bridge.normalized,
  SHIGURE.Transitivity.Bridge.normalized_quasiIso,
  SHIGURE.Transitivity.Bridge.absoluteDerivedIso,
  SHIGURE.Transitivity.Bridge.layer_nontrivial,
  SHIGURE.Transitivity.Bridge.return_not_injective,
  SHIGURE.Transitivity.Bridge.standard_not_injective,
  SHIGURE.Transitivity.Bridge.equalize,
  SHIGURE.Transitivity.Bridge.dies,
  SHIGURE.Transitivity.Bridge.returnMap,
  SHIGURE.Transitivity.Bridge.front,
  SHIGURE.Transitivity.Bridge.front_h,
  SHIGURE.Transitivity.Bridge.front_v,
  SHIGURE.Transitivity.Bridge.toOriginal,
  SHIGURE.Transitivity.Bridge.double,
  SHIGURE.Transitivity.Bridge.original,
  SHIGURE.Transitivity.Bridge.line,
  SHIGURE.Transitivity.Bridge.line_d,
  SHIGURE.Transitivity.Bridge.layer_d,
  SHIGURE.Transitivity.Bridge.toOriginal_natural,
  SHIGURE.Transitivity.Bridge.inner,
  SHIGURE.Transitivity.Bridge.source,
  SHIGURE.Transitivity.Bridge.project,
  SHIGURE.Transitivity.Bridge.project_app,
  SHIGURE.Transitivity.Bridge.middle,
  SHIGURE.Transitivity.Bridge.middle_quasiIso,
  SHIGURE.Transitivity.Bridge.front_surjective,
  SHIGURE.Transitivity.Bridge.front_quasiIso,
  SHIGURE.Transitivity.Bridge.vertex,
  SHIGURE.Transitivity.Bridge.return_surjective,
  SHIGURE.Transitivity.Bridge.return_quasiIso,
  SHIGURE.Transitivity.Bridge.back_eq,
  SHIGURE.Transitivity.Bridge.back_onto,
  SHIGURE.Transitivity.Bridge.back_zero,
  SHIGURE.Transitivity.Bridge.back_succ,
  SHIGURE.Transitivity.Bridge.standard_surjective,
  SHIGURE.Transitivity.Bridge.standard_quasiIso
]

end SHIGURE.AxiomAudit.Part4Bridge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Bridge
