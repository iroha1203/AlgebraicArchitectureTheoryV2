import Formal.SHIGURE.Part4.Ariadne.AdjustmentPath

/-! # Vertex reidentification and its effect on paths in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection
variable (R : Selection p q X)

/-- The degree zero differential in (11.3). -/
def d0 : R.C0 →+ R.C1 where
  toFun b e := b e.2.1 - R.edgeRho e (b e.1)
  map_zero' := by funext e; simp
  map_add' b c := by funext e; simp only [Pi.add_apply, map_add, add_sub_add_comm]

/-- The endpoint formula for one edge. -/
theorem d0_edge (b : R.C0) (e : Edge V) :
    R.d0 b e = b e.2.1 - R.edgeRho e (b e.1) := rfl

/-- Intermediate vertex terms cancel on every path. -/
theorem T_d0 (b : R.C0) (a : Path x y) :
    R.T (R.d0 b) a = b y - R.rho a (b x) := by
  induction a with
  | nil => rw [T_nil, rho_nil, sub_self]
  | @cons y z a e ih =>
    have h := R.rho_comp a e.toPath (b x)
    change R.rho (a.cons e) _ = R.edgeRho ⟨y, z, e⟩ _ at h
    rw [T, ih, map_sub, d0_edge, h, add_comm, sub_add_sub_cancel]

end Selection
end SHIGURE.Ariadne
