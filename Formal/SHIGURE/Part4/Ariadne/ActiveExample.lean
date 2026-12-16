import Formal.SHIGURE.Part4.Ariadne.ActiveData
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Independent primitive tests on the two named loops of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The same identity map on each loop, with the regular action on the carrier. -/
def identityData : ActionData (selection G) :=
  ActionData.regular (R := selection G) (fun _ b => b)

/-- Both named edges intertwine every group element. -/
theorem identity_equivariant : (identityData G).Equivariant := by
  intro e g b
  exact congrArg (fun a : (selection G).A e.2.1 => (identityData G).action e.2.1 |>.vadd a b)
    (rho_eq_self G e.2.2.toPath g).symm

/-- The face is satisfied when the comparison is the identity. -/
theorem identity_laws : (identityData G).Laws (frame 1) := by
  intro f b
  rw [(delta_iff 1 f).mpr rfl]
  exact ((identityData G).action (cells.tgt f)).zero_vadd b

/-- A nonempty primitive model independent of any solution coordinates. -/
def identityModel : Active (frame (1 : G)) where
  toActionData := identityData G
  equivariant := identity_equivariant G
  laws := identity_laws G

/-- A different comparison can obstruct the face with the same equivariant maps. -/
theorem identity_fails (g : G) (h : g ≠ 1) : ¬ (identityData G).Laws (frame g) := by
  intro e
  have t := e () (0 : (selection G).A vertex)
  change (frame g).delta () + 0 = 0 at t
  rw [add_zero] at t
  exact h ((delta_iff g ()).mp t)

/-- The two constant maps also pass the face test for the trivial comparison. -/
def constantData : ActionData (selection G) :=
  ActionData.regular (R := selection G) (fun _ _ => 0)

/-- Equal composites still pass the face test. -/
theorem constant_laws : (constantData G).Laws (frame 1) := by
  intro f b
  change (frame (1 : G)).delta f + 0 = 0
  rw [(delta_iff 1 f).mpr rfl, zero_add]

/-- The constant maps fail the action test at a nonzero group element. -/
theorem constant_fails (g : G) (h : g ≠ 1) : ¬ (constantData G).Equivariant := by
  intro e
  let l : Edge (Quiver.SingleObj Bool) := ⟨vertex, vertex, Quiver.SingleObj.toHom false⟩
  have t := e l ((frame g).delta ()) (0 : (selection G).A vertex)
  change (0 : (selection G).A vertex) = (selection G).rho l.2.2.toPath ((frame g).delta ()) + 0 at t
  rw [rho_eq_self, add_zero] at t
  exact h ((delta_iff g ()).mp t.symm)

end SHIGURE.Ariadne.ReferenceExample
