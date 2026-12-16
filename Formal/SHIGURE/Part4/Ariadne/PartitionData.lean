import Formal.SHIGURE.Part4.Ariadne.SpaceTerms

/-! # Elimination by named supports in Theorem 11.7

## Implementation notes

A set of external edges suffices to describe the interaction of one
piece with all other pieces. This also works when assembling an
intermediate region. Both subspaces use the original relative edge
space, so no reindexing is needed when an edge becomes internal.
-/

noncomputable section
namespace SHIGURE.Ariadne.Partition
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
variable (L : Layout K) (O : Set (Edge V))

/-- The always allowed edges that no external piece sees. -/
def internalEdges : Set (Edge V) := L.always \ O

/-- Candidates are public regardless of whether another piece uses them. -/
def publicEdges : Set (Edge V) := L.candidates ∪ (L.always ∩ O)

/-- Every nonfixed edge belongs to one of the two sets. -/
theorem classified (e : Edge V) :
    e ∉ L.P.edges ↔ e ∈ internalEdges L O ∨ e ∈ publicEdges L O := by
  rw [L.partition]
  constructor
  · rintro (ha | hc)
    · by_cases ho : e ∈ O
      · exact .inr (.inr ⟨ha, ho⟩)
      · exact .inl ⟨ha, ho⟩
    · exact .inr (.inl hc)
  · rintro (hi | hc | ha)
    · exact .inl hi.1
    · exact .inr hc
    · exact .inl ha.1

/-- A public edge is never internal. -/
theorem exclusive (e : Edge V) (h : e ∈ internalEdges L O) : e ∉ publicEdges L O :=
  fun g => g.elim h.1.2 (fun a => h.2 a.2)

variable (U : Closed K) (R : Selection p q X) [∀ x, Module k (R.A x)]

/-- Corrections supported on a specified set of edge names. -/
def supported (S : Set (Edge V)) : Submodule k (Space.C1 k L.P U R) where
  carrier := {a | ∀ e : U.edges, e.val ∉ S → a.val e = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro a b ha hb e h
    change a.val e + b.val e = 0
    rw [ha e h, hb e h, add_zero]
  smul_mem' := by
    intro r a ha e h
    change r • a.val e = 0
    rw [ha e h, smul_zero]

/-- The space X of private corrections. -/
abbrev Private := supported k L U R (internalEdges L O)

/-- The space Z of retained public values. -/
abbrev Public := supported k L U R (publicEdges L O)

end SHIGURE.Ariadne.Partition
