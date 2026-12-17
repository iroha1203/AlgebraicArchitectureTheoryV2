import Formal.SHIGURE.Part4.Ariadne.RenameFace
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # The fixed and candidate names of a comparison in Theorem 11.9

## Implementation notes

A candidate name is a subtype of named edges in each layout.
Use the induced bijection to express identity on the abstract
candidate names even if the vertex types differ. As in the repair
definition, only the fixed vertices and edges are needed here.
-/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}

/-- The conditions on primitive names for transporting fixed and
forbidden entries in Theorem 11.9. -/
structure Marking (C : Comparison H H') (L : Layout K) (M : Layout K') : Prop where
  /-- The prescribed vertices are identified. -/
  vertices : ∀ x, C.names.vertex x ∈ M.P.vertices ↔ x ∈ L.P.vertices
  /-- The prescribed edges are identified. -/
  edges : ∀ a, C.names.edges a ∈ M.P.edges ↔ a ∈ L.P.edges
  /-- Candidate names agree via the edge bijection. -/
  candidates : ∀ a, C.names.edges a ∈ M.candidates ↔ a ∈ L.candidates

/-- Match candidate names with their membership proofs. -/
def names (D : Marking C L M) : L.Candidate ≃ M.Candidate :=
  C.names.edges.subtypeEquiv fun a => (D.candidates a).symm

/-- The permission set in the second presentation. -/
def scope (D : Marking C L M) (S : Set L.Candidate) : Set M.Candidate :=
  (names D).symm ⁻¹' S

/-- The comparison takes the same decision on corresponding names. -/
theorem mem_scope (D : Marking C L M) (S : Set L.Candidate) (e : L.Candidate) :
    names D e ∈ scope D S ↔ e ∈ S := by
  rw [scope, Set.mem_preimage, Equiv.symm_apply_apply]

end SHIGURE.Ariadne.Relabel
