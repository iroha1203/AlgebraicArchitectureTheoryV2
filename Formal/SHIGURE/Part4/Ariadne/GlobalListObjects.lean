import Formal.SHIGURE.Part4.Ariadne.GlobalListScope
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Identifying the direct finite enumeration of global repairs -/

noncomputable section
namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Space
variable [DecidableEq k] [Fintype L.Candidate] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
  [Fintype (G1 k L.P R)] (ys : List (G2 k L.P R →ₗ[k] k))
  (sy : ∀ y y' : G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y')
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (e : L.P.Fixed H)

/-- Step 5. Supply the global differential and the negative of the
defect on the fixed relative complex to the direct filter. -/
def solutions : Finset (G1 k L.P R) :=
  objects S rows ys (globalD1 k lin L.P) (-L.P.defect H e)

include sep sy in
/-- Theorem 11.7, step 5. Membership in the directly computed list
means exactly support at this scope and the signed face equation. -/
theorem mem_solutions (a : G1 k L.P R) :
    a ∈ solutions S rows ys lin e ↔ a.val ∈ L.C1 R S ∧ R.d1 K a.val = -H.delta := by
  simp only [solutions, objects, Finset.mem_filter, Finset.mem_univ, true_and,
    permitted_iff S rows sep, Effective.equal_iff ys sy]
  exact and_congr_right fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Step 5. Recover each global solution once, keeping its actual
cochain. The projection and face equations use the supplied bases. -/
def solutionEquiv (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
    (sy : ∀ y y' : G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y') :
    ↥(solutions S rows ys lin e) ≃ Solution H L S where
  toFun a :=
    let h := (mem_solutions S rows sep ys sy lin e a.val).mp a.property
    ⟨⟨a.val.val, h.1⟩, h.2⟩
  invFun t := ⟨⟨t.h.val, t.h.property.1⟩,
    (mem_solutions S rows sep ys sy lin e _).mpr ⟨t.h.property, t.equation⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.GlobalList
