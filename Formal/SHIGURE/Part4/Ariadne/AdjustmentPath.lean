import Formal.SHIGURE.Part4.Ariadne.ReferenceAgreement
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-! # Corrections along paths in Construction 11.2

## Implementation notes

Use dependent functions over all named edges. Recursion follows the
last edge of the quiver path. Its transport acts only on the incoming
correction, so each value lies in the group of the final vertex.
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

/-- A kernel element at each vertex. -/
abbrev C0 := ∀ v : V, R.A v

/-- A kernel element at the target of each named edge. -/
abbrev C1 := ∀ e : Edge V, R.A e.2.1

/-- The path correction of (11.3). -/
def T (h : R.C1) {x : V} : ∀ {y : V}, Path x y → R.A y
  | _, .nil => 0
  | _, .cons a e => R.edgeRho ⟨_, _, e⟩ (T h a) + h ⟨_, _, e⟩

/-- The empty path contributes zero. -/
theorem T_nil (h : R.C1) (x : V) : R.T h (.nil : Path x x) = 0 := rfl

/-- A single edge contributes the specified correction at that edge. -/
theorem T_edge (h : R.C1) (e : x ⟶ y) : R.T h e.toPath = h ⟨x, y, e⟩ := by
  rw [Hom.toPath, T, T_nil, map_zero, zero_add]

/-- Appending a path transports the first correction along the second path. -/
theorem T_comp (h : R.C1) (a : Path x y) (b : Path y z) :
    R.T h (a.comp b) = R.rho b (R.T h a) + R.T h b := by
  induction b with
  | nil => rw [Path.comp_nil, R.rho_nil, R.T_nil, add_zero]
  | @cons y z b e ih =>
    have he := R.rho_comp b e.toPath (R.T h a)
    change R.rho (b.cons e) _ = R.edgeRho ⟨y, z, e⟩ _ at he
    rw [Path.comp_cons, T, ih, map_add, add_assoc, he]; rfl

/-- Path correction is additive, without requiring the set of edges to be finite. -/
def correction (a : Path x y) : R.C1 →+ R.A y where
  toFun h := R.T h a
  map_zero' := by
    induction a with
    | nil => rfl
    | cons _ _ ih => rw [T, ih, map_zero, Pi.zero_apply, add_zero]
  map_add' h k := by
    induction a with
    | nil => exact (zero_add _).symm
    | cons _ _ ih => rw [T, T, T, ih, map_add, Pi.add_apply, add_add_add_comm]

end Selection
end SHIGURE.Ariadne
