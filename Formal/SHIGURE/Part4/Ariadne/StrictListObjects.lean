import Formal.SHIGURE.Part4.Ariadne.SharedTestGlue
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-! # Assembling the enumerations of all local objects in Theorem 11.7 -/

namespace SHIGURE.Ariadne.StrictList
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
open SharedTest
variable [DecidableEq k] [Fintype J] [DecidableEq J]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
variable [∀ i, Fintype (C i).Obj] [Fintype (Edges C)] [Fintype (Candidates C)]
  (S : Set L.Candidate) [DecidablePred (· ∈ S)]

/-- Step 5. Form the finite product of the local listings of (11.9).
Use the public coordinates alone to test permissions and matching. -/
def families : Finset (∀ i, (C i).Obj) :=
  Finset.univ.filter fun a => accept C rows S a = true

include sep in
/-- Step 5. The accepted families are exactly the allowed ones whose
values agree on each overlap. The vertex bases supply separating rows. -/
theorem mem_families (a : ∀ i, (C i).Obj) :
    a ∈ families C rows S ↔ (∀ i, (C i).Allowed S (a i)) ∧ Agree C a := by
  simp only [families, Finset.mem_filter, Finset.mem_univ, true_and, accept, Bool.and_eq_true,
    allowed_iff C rows sep, edges_iff C rows sep]

/-- Step 5. The strict family is constructed directly from its entry
in the finite list, independently of the original global equation. -/
def objectEquiv (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b) :
    ↥(families C rows S) ≃ Glue C S where
  toFun p :=
    let h := (mem_families C rows sep S p.val).mp p.property
    ⟨p.val, h.1, h.2⟩
  invFun a := ⟨a.point, (mem_families C rows sep S _).mpr ⟨a.allowed, a.agree⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.StrictList
