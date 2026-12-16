import Formal.SHIGURE.Part4.Ariadne.ActionLawData

/-! # Comparison squares for regular actions in Proposition 11.5a

## Implementation notes

The comparison has to commute with every named operation on every input.
We construct its actual vertex maps by translation and use equivariance
to extend the square at zero to all inputs. Checking only the square at
zero would lose this requirement for raw operations.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}

namespace RegularMap
variable {R : Selection p q X} {op op' : ActiveOps R.A}

/-- At the origins, (11.3) subtracts the source translation transported
along the edge. This calculation uses only the values of the two operations at zero. -/
theorem read_eq_add_d0_iff (b : R.C0) :
    ActionData.read R op' = ActionData.read R op + R.d0 b ↔
      ∀ e : Edge V, op e 0 + b e.2.1 = R.edgeRho e (b e.1) + op' e 0 := by
  rw [funext_iff]
  exact forall_congr' fun e => by
    change op' e 0 = op e 0 + R.d0 b e ↔ _
    rw [R.d0_edge, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm (op' e 0), eq_comm]

/-- In Proposition 11.5a, evaluating each comparison square at zero needs
only the equivariance of the target operation to read off the cochain equation. -/
theorem read_eq_add_d0 (f : RegularMap R op op')
    (hop' : (ActionData.regular (R := R) op').Equivariant) :
    ActionData.read R op' = ActionData.read R op + R.d0 f.offset := by
  apply (read_eq_add_d0_iff (op := op) (op' := op') f.offset).mpr
  intro e
  calc
    op e 0 + f.offset e.2.1 = f.app e.2.1 (op e 0) := (f.translation _ _).symm
    _ = op' e (f.offset e.1) := f.square e 0
    _ = _ := (ActionData.regular_equivariant_iff R op').mp hop' e (f.offset e.1)

/-- Recover the primitive comparison in Proposition 11.5a from its vertex
cochain. Both equivariance Laws enter when checking the square away from zero. -/
def ofEquation (hop : (ActionData.regular (R := R) op).Equivariant)
    (hop' : (ActionData.regular (R := R) op').Equivariant) (b : R.C0)
    (h : ActionData.read R op' = ActionData.read R op + R.d0 b) :
    RegularMap R op op' where
  app x a := a + b x
  equivariant _ _ _ := add_assoc _ _ _
  square e a := by
    have he := (read_eq_add_d0_iff (op := op) (op' := op') b).mp h e
    rw [(ActionData.regular_equivariant_iff R op).mp hop e a,
      (ActionData.regular_equivariant_iff R op').mp hop' e (a + b e.1),
      map_add, add_assoc, add_assoc, he]

/-- Evaluation at every vertex recovers the original parameter of
`ofEquation`, including at vertices incident to no named operation. -/
theorem offset_ofEquation (hop : (ActionData.regular (R := R) op).Equivariant)
    (hop' : (ActionData.regular (R := R) op').Equivariant) (b : R.C0)
    (h : ActionData.read R op' = ActionData.read R op + R.d0 b) :
    (ofEquation hop hop' b h).offset = b := by
  funext x
  exact zero_add (b x)

end RegularMap
end SHIGURE.Ariadne
