import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolAction
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOrigins

/-! # Equation (13.5) for the represented torsor -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Alternating CountableTower

/-- The overlap element really takes the left origin to the right one. -/
theorem translates :
    act _ cocycle (specOverMap fromTwo.toIntAlgHom ≫ leftPoint) =
      specOverMap fromThree.toIntAlgHom ≫ rightPoint := by
  apply (read _).injective
  rw [read_act,cocycle,shift_gap]

/-- The full cocycle agrees with the Čech difference on the chosen edge. -/
theorem comparison :
    linear (Alternating.cut code_edge.dvd) (lifts.difference choices edge) = cocycle :=
  actual_gap.trans cocycle_eq.symm

/-- Evaluate the class of this torsor via the concrete quotient by
dyadic changes of origin. The sign uses target minus source. -/
theorem marked_class :
    cechIso lifts.specified = project (cocycle.val 0) ∧
    (cocycle.val 0).val = -1 / 3 ∧
    lifts.specified ≠ 0 ∧ addOrderOf lifts.specified = 3 := by
  rw [cocycle_eq]
  exact ⟨specified_value,Alternating.value,specified_ne,specified_order⟩

end SHIGURE.Protocol
