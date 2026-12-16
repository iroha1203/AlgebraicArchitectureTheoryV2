import Formal.SHIGURE.Part4.Ariadne.AdjustmentPath

/-! # Actual corrected operations in Lemma 11.3

## Implementation notes

Correct the lift at the target, not just a cochain label. This keeps
the core fixed and gives a direct path formula for the operation which
will be tested by the face comparisons of Definition 11.4.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection
variable (R : Selection p q X)

variable (h : R.C1)

/-- The corrected lift of the selected core. -/
def newLift (e : Edge V) : Vertical (p ⋙ q) (X e.2.1) := R.iota (h e) * R.lift e

/-- The correction belongs to the kernel, so the reselection does not change. -/
theorem newLift_over (e : Edge V) : projection p q _ (R.newLift h e) = R.core e := by
  rw [newLift, map_mul, iota, projection_inclusion, one_mul, R.over]

/-- The corrected family of actual arrows. -/
def adjusted : Operations X := fun e => R.base e ≫ R.act (h e)

/-- Apply the corrected lift to the original edge to obtain the very same arrow. -/
theorem adjusted_eq (e : Edge V) :
    R.adjusted h e = R.original e ≫ arrow (R.newLift h e) := by
  rw [adjusted, base, newLift, arrow_mul, Category.assoc]
  rfl

/-- The corrected edge has unchanged projection. -/
theorem adjusted_map (e : Edge V) : p.map (R.adjusted h e) = p.map (R.base e) := by
  rw [adjusted, p.map_comp, act_map, Category.comp_id]

/-- The corrected edge remains strong over the composite. -/
theorem adjusted_strong (e : Edge V) : Strong (p ⋙ q) (R.adjusted h e) :=
  Strong.comp (R.base_strong e) (Strong.iso _ (R.iota (h e)).val)

/-- The action along a corrected path is exactly that of the transported sum. -/
theorem adjusted_path (a : Path x y) :
    Operations.path (R.adjusted h) a = R.path a ≫ R.act (R.T h a) := by
  induction a with
  | nil => rw [R.T_nil, R.act_zero, Category.comp_id]; rfl
  | @cons y z a e ih =>
    have he := R.edge_spec ⟨y, z, e⟩ (R.T h a)
    change R.base ⟨y, z, e⟩ ≫ R.act (R.edgeRho ⟨y, z, e⟩ (R.T h a)) =
      R.act (R.T h a) ≫ R.base ⟨y, z, e⟩ at he
    rw [Operations.path_cons, ih, adjusted, T, add_comm, R.act_add, Category.assoc,
      ← Category.assoc (R.act (R.T h a)), ← he, Category.assoc,
      ← Category.assoc (R.path a)]
    rfl

end Selection
end SHIGURE.Ariadne
