import Formal.SHIGURE.Part4.Ariadne.ActionLawData
import Formal.SHIGURE.Part4.Ariadne.ActiveTest
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # Independent admissibility and comparison tests for Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample ActionData
universe u
variable (G : Type u) [CommGroup G]

/-- Both loop operations have the reference value even when all changes are forbidden. -/
theorem identity_pinned : Pinned (selection G) layout ∅ (identityData G).op :=
  ⟨fun e _ b => (rho_eq_self G e.2.2.toPath b).symm,
    fun e _ b => (rho_eq_self G e.val.2.2.toPath b).symm⟩

/-- An admissible target given just by its two identity maps. -/
theorem identity_allowed : Allowed (frame (1 : G)) layout ∅ (identityData G).op :=
  ⟨identity_equivariant G, identity_laws G, identity_pinned G⟩

/-- This accepted output supplies a genuine change from the empty source. -/
theorem identity_change : (identity_allowed G).change = Active.state (identityModel G) :=
  rfl

/-- With a nontrivial comparison the same pinned operations fail the face Law. -/
theorem identity_rejected (g : G) (h : g ≠ 1) :
    ¬ Allowed (frame g) layout ∅ (identityData G).op :=
  fun a => identity_fails G g h a.laws

/-- On the forbidden second edge even a constant map must agree at every input. -/
theorem constant_unpinned (g : G) (h : g ≠ 1) :
    ¬ Pinned (selection G) layout ∅ (constantData G).op := by
  intro k
  let e : layout.Candidate := ⟨⟨vertex, vertex, true⟩, rfl⟩
  have t := k.2 e (fun a => a) ((frame g).delta ())
  exact h ((delta_iff g ()).mp (((rho_eq_self G e.val.2.2.toPath _).symm).trans t.symm))

/-- The neutral translation preserves the marked origin. -/
theorem pointed_one : RegularMap.Pointed layout (shiftMap G 1) := by
  intro x _
  change (0 : (selection G).A x) + coordinate x 1 = 0
  rw [zero_add]
  exact (selection G).act_injective rfl

/-- A nontrivial translation preserves the two operations but fails the origin test. -/
theorem not_pointed (g : G) (hg : g ≠ 1) : ¬ RegularMap.Pointed layout (shiftMap G g) := by
  intro h
  have e := h vertex trivial
  change (0 : (selection G).A vertex) + coordinate vertex g = 0 at e
  rw [zero_add] at e
  exact hg (congrArg ((selection G).act (x := vertex)) e)

end SHIGURE.Ariadne.ReferenceExample
