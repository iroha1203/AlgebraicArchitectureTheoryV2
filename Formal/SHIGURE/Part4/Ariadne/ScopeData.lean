import Formal.SHIGURE.Part4.Ariadne.ScopeFixed

/-! # Allowed repairs and scoped cochains in Definition 11.4

## Implementation notes

An edge already carries its name in the quiver, even when there are
parallel edges. Mark the candidates explicitly, taking the rest of
the complement of the fixed part as always allowed. This avoids
reindexing a scope when changing the reference lifts.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

/-- A fixed region and a choice of named candidate edges in Construction 11.2. -/
structure Layout (K : Cells V) where
  /-- The closed region whose reference operations are to be preserved. -/
  P : Closed K
  /-- The candidate edges, with their original names. -/
  candidates : Set (Edge V)
  /-- Only edges outside the fixed part can be candidates. -/
  outside : ∀ e ∈ candidates, e ∉ P.edges

namespace Layout
variable (L : Layout K)

/-- Named candidates, the index type of permission sets. -/
abbrev Candidate := ↥L.candidates

/-- The set of always allowed edges outside the fixed part. -/
def always : Set (Edge V) := {e | e ∉ L.P.edges ∧ e ∉ L.candidates}

/-- Every edge outside the fixed part is in exactly one of the two classes. -/
theorem partition (e : Edge V) :
    e ∉ L.P.edges ↔ e ∈ L.always ∨ e ∈ L.candidates := by
  by_cases he : e ∈ L.candidates
  · exact ⟨fun _ => .inr he, fun _ => L.outside e he⟩
  · exact ⟨fun h => .inl ⟨h, he⟩, fun h => h.elim And.left (fun k => (he k).elim)⟩

/-- A candidate is never always allowed. -/
theorem disjoint (e : L.Candidate) : e.val ∉ L.always := fun h => h.2 e.property

variable (R : Selection p q X) (S : Set L.Candidate)

/-- The edge subgroup of (11.4), with arbitrary values allowed on
always allowed edges and selected candidates. -/
def C1 : AddSubgroup R.C1 where
  carrier := {h | h ∈ L.P.rel1 R ∧ ∀ e : L.Candidate, e ∉ S → h e.val = 0}
  zero_mem' := ⟨(L.P.rel1 R).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨(L.P.rel1 R).add_mem ha.1 hb.1, fun e he => by
      rw [Pi.add_apply, ha.2 e he, hb.2 e he, zero_add]⟩
  neg_mem' := by
    intro a ha
    exact ⟨(L.P.rel1 R).neg_mem ha.1, fun e he => by
      rw [Pi.neg_apply, ha.2 e he, neg_zero]⟩

/-- Vertex cochains must vanish on the fixed vertices and preserve
the forbidden edge labels under reidentification. -/
def C0 : AddSubgroup R.C0 := L.P.rel0 R ⊓ (L.C1 R S).comap R.d0

/-- Membership is exactly the fixed and forbidden edge conditions in (11.4). -/
theorem mem_C1 (h : R.C1) : h ∈ L.C1 R S ↔
    h ∈ L.P.rel1 R ∧ ∀ e : L.Candidate, e ∉ S → h e.val = 0 := Iff.rfl

/-- The vertex condition in (11.4) tests its differential on forbidden edges. -/
theorem mem_C0 (b : R.C0) : b ∈ L.C0 R S ↔
    b ∈ L.P.rel0 R ∧ R.d0 b ∈ L.C1 R S := Iff.rfl

/-- Equation (11.4) has no further restriction on faces. -/
abbrev C2 := L.P.rel2 R

/-- Equation (11.4) has no further restriction in degree three. -/
abbrev C3 := L.P.rel3 R

end Layout
end SHIGURE.Ariadne
