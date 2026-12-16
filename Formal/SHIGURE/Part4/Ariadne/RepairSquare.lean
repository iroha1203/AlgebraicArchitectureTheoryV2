import Formal.SHIGURE.Part4.Ariadne.RepairRealize

/-! # Reidentification of adjusted operations in Theorem 11.5

Write the conjugation of Definition 11.4 as a commutative square.
Equation (11.1) transports the source action to the target, where
both composites can be compared in the additive projection kernel.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}

/-- For one edge, the strong lifting hypotheses of Setting 11.1 let us
cancel the reference operation. The transported source term therefore
enters the correction with the minus sign of (11.3). -/
theorem Selection.square_edge_iff (R : Selection p q X) (h k : R.C1) (b : R.C0)
    (e : Edge V) :
    R.adjusted h e ≫ R.act (b e.2.1) = R.act (b e.1) ≫ R.adjusted k e ↔
      k e = h e + R.d0 b e := by
  have transport : R.base e ≫ R.act (R.edgeRho e (b e.1)) = R.act (b e.1) ≫ R.base e :=
    R.edge_spec e (b e.1)
  have hl : Strong p (R.base e) := Strong.first (R.base_strong e) (R.base_projected e)
  change (R.base e ≫ R.act (h e)) ≫ R.act (b e.2.1) =
    R.act (b e.1) ≫ R.base e ≫ R.act (k e) ↔ _
  rw [Category.assoc, ← Category.assoc (R.act (b e.1)), ← transport, Category.assoc,
    ← R.act_add, ← R.act_add, R.d0_edge, ← add_sub_assoc, eq_sub_iff_add_eq,
    add_comm (h e) (b e.2.1)]
  constructor
  · intro hs
    exact (R.cancel_act hl hs).symm
  · intro hk
    rw [hk]

/-- The arrow equation of Theorem 11.5 for arbitrary edge corrections.
Keeping the vertex cochain fixed allows the support conditions of (11.4)
to be imposed separately. -/
theorem Selection.square_iff (R : Selection p q X) (h k : R.C1) (b : R.C0) :
    (∀ e : Edge V, R.adjusted h e ≫ R.act (b e.2.1) = R.act (b e.1) ≫ R.adjusted k e) ↔
      k = h + R.d0 b := by
  rw [funext_iff]
  exact forall_congr' (R.square_edge_iff h k b)

end SHIGURE.Ariadne
