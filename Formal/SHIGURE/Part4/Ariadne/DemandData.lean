import Formal.SHIGURE.Part4.Ariadne.SpaceGlobal
import Mathlib.LinearAlgebra.Pi

/-! # The permission subspaces of Theorem 11.8

## Implementation notes

Keep the original relative edge arrays. The empty permission set
retains every always allowed edge and no candidate. The linear map
for a single candidate uses the actual kernel at its target.
-/

noncomputable section
namespace SHIGURE.Ariadne.Demand
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space

/-- Theorem 11.8. Relative corrections supported on the always
allowed edges and the named candidates in the scope. -/
def scope (S : Set L.Candidate) : Submodule k (G1 k L.P R) where
  carrier := {h | ∀ d : L.Candidate, d ∉ S → h.val d.val = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb d hd
    change a.val d.val + b.val d.val = 0
    rw [ha d hd, hb d hd, zero_add]
  smul_mem' := by
    intro r a ha d hd
    change r • a.val d.val = 0
    rw [ha d hd, smul_zero]

/-- The scope uses exactly the support condition of (11.4). -/
theorem mem_scope (S : Set L.Candidate) (h : G1 k L.P R) :
    h ∈ scope k L R S ↔ h.val ∈ L.C1 R S :=
  ⟨fun a => ⟨h.property, a⟩, fun a => a.2⟩

/-- Theorem 11.8. Insert one value, preserving all fixed edges. -/
def slot (d : L.Candidate) : R.A d.val.2.1 →ₗ[k] G1 k L.P R := by
  classical
  refine (LinearMap.single k (fun e : Edge V => R.A e.2.1) d.val).codRestrict
    (G1 k L.P R) fun a => ?_
  refine funext fun e => ?_
  change (Pi.single d.val a : ∀ b : Edge V, R.A b.2.1) e.val = 0
  apply Pi.single_eq_of_ne
  exact fun h => L.outside d.val d.property (h ▸ e.property)

/-- At its own candidate the insertion preserves the value. -/
theorem slot_self (d : L.Candidate) (a : R.A d.val.2.1) :
    (slot k L R d a).val d.val = a := by
  classical
  exact Pi.single_eq_same _ _

/-- A single insertion has no effect at any other edge. -/
theorem slot_other (d : L.Candidate) (a : R.A d.val.2.1) (e : Edge V)
    (he : e ≠ d.val) : (slot k L R d a).val e = 0 := by
  classical
  exact Pi.single_eq_of_ne he _

end SHIGURE.Ariadne.Demand
