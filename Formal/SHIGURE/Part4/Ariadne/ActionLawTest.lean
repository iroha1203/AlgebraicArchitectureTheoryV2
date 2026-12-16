import Formal.SHIGURE.Part4.Ariadne.ActionLawExample
import Formal.SHIGURE.Part4.Ariadne.ActionLawArrows
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample

/-! # A comparison with nonzero parameter and zero differential in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample ActionData
universe u
variable (G : Type u) [CommGroup G]

/-- Both edges remain forbidden, now with the vertex free. -/
theorem free_allowed : Allowed (frame (1 : G)) freeLayout ∅ (identityData G).op :=
  ⟨identity_equivariant G, identity_laws G, fun _ h => False.elim h,
    fun e _ b => (rho_eq_self G e.val.2.2.toPath b).symm⟩

/-- Every translation satisfies the comparison test in this scope. -/
theorem shift_pointed (g : G) : RegularMap.Pointed freeLayout (shiftMap G g) :=
  fun _ h => False.elim h

/-- The forbidden-edge equation follows even for a nontrivial translation. -/
theorem shift_differential (g : G) (e : Edge (Quiver.SingleObj Bool)) :
    (selection G).d0 (shiftMap G g).offset e = 0 :=
  (shiftMap G g).forbidden_zero (shift_pointed G g) (free_allowed G) (free_allowed G)
    ⟨e, trivial⟩ (fun h => h)

/-- The comparison still records the nonzero translation parameter. -/
theorem shift_parameter (g : G) (hg : g ≠ 1) :
    (RegularMap.comparisonEquiv (free_allowed G) (free_allowed G)
      ⟨shiftMap G g, shift_pointed G g⟩).b.val vertex ≠ 0 := by
  intro h
  change (0 : (selection G).A vertex) + coordinate vertex g = 0 at h
  rw [zero_add] at h
  exact hg (congrArg ((selection G).act (x := vertex)) h)

end SHIGURE.Ariadne.ReferenceExample
