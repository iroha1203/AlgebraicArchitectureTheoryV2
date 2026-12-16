import Formal.SHIGURE.Part4.Ariadne.ActiveComparison
import Formal.SHIGURE.Part4.Ariadne.ActiveRegular
import Formal.SHIGURE.Part4.Ariadne.RepairEquation

/-! # Primitive tests for admissible changes in Proposition 11.5a

## Implementation notes

The source and the regular actions are prescribed by the theory.
Specifying the edge functions specifies all remaining primitive data,
including for operations that fail the tests. The source map is unique
because the active source is empty. The tests only use the operations,
the actions and the external constants. The cochain equation will be
derived from these tests.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionData

/-- The fixed and forbidden edges have their original linear maps at every input. -/
def Pinned (R : Selection p q X) (L : Layout K) (S : Set L.Candidate) (op : ActiveOps R.A) :
    Prop :=
  (∀ e ∈ L.P.edges, ∀ b, op e b = R.edgeRho e b) ∧
    (∀ e : L.Candidate, e ∉ S → ∀ b, op e.val b = R.edgeRho e.val b)

/-- Primitive admissibility for changes to regular models in Proposition 11.5a. -/
structure Allowed (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    (op : ActiveOps R.A) : Prop where
  /-- The named operations preserve the external actions. -/
  equivariant : (regular (R := R) op).Equivariant
  /-- The face relations hold on the entire active carriers. -/
  laws : (regular (R := R) op).Laws H
  /-- The fixed and forbidden operations have the declared values. -/
  pinned : Pinned R L S op

/-- The genuine target of a change that passes the primitive tests. -/
def Allowed.target {op : ActiveOps R.A} (h : Allowed H L S op) : Active H :=
  Active.regular H op h.equivariant h.laws

/-- The actual change, with its source model and state morphism. -/
def Allowed.change {op : ActiveOps R.A} (h : Allowed H L S op) :
    Active.initialModel H ⟶ h.target :=
  Active.state _

end ActionData

/-- The only extra requirement on a comparison between admissible endpoints. -/
def RegularMap.Pointed {op op' : ActiveOps R.A} (L : Layout K) (f : RegularMap R op op') :
    Prop := ∀ x ∈ L.P.vertices, f.app x 0 = 0

end SHIGURE.Ariadne
