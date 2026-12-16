import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # Local permissions and vertex translations in Theorem 11.7

## Implementation notes

The full subcategory of the action groupoid keeps the original labels
between permitted points. Restricting the labels at the endpoints of a
forbidden edge would discard translations that fix the edge value.
-/

noncomputable section
namespace SHIGURE.Ariadne.Assembly.Chart
open Blocks Fiber
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R}
  (C : Chart k L H) {S T : Set L.Candidate}

/-- Permission inclusion in (11.8) only removes tests on public values. -/
theorem allowed_mono (hST : S ⊆ T) : C.Allowed S ≤ C.Allowed T :=
  fun _ ha d h hd => ha d h fun hs => hd (hST hs)

/-- Evaluate the public part of (11.10) at an original edge name. -/
theorem value_move (a : C.Obj) (b : Space.C0 k L.P C.U R) (d : C.U.edges) :
    C.value ⟨move _ C.lift a.point b⟩ d =
      C.value a d + ((actual k C.lin L C.O C.U H C.fixed).c b).val.val d := rfl

/-- Theorem 11.7, second step. From a permitted source, a vertex label
is admissible exactly when its public displacement fixes every forbidden candidate. -/
theorem allowed_move_iff {a : C.Obj} (ha : C.Allowed S a) (b : Space.C0 k L.P C.U R) :
    C.Allowed S ⟨move _ C.lift a.point b⟩ ↔
      ∀ (d : L.Candidate) (h : d.val ∈ C.U.edges), d ∉ S →
        ((actual k C.lin L C.O C.U H C.fixed).c b).val.val ⟨d.val, h⟩ = 0 := by
  constructor
  · intro hb d h hd
    have e := hb d h hd
    rwa [value_move, ha d h hd, zero_add] at e
  · intro hb d h hd
    rw [value_move, ha d h hd, zero_add, hb d h hd]

/-- The local factor of (11.8) after testing the forbidden candidates. -/
abbrev Scoped (S : Set L.Candidate) :=
  ObjectProperty.FullSubcategory (C.Allowed S)

/-- Inverses for the restricted action in (11.8) come from the original groupoid. -/
instance scopedGroupoid (S : Set L.Candidate) : Groupoid (C.Scoped S) :=
  Groupoid.ofFullyFaithfulToGroupoid (ObjectProperty.ι (C.Allowed S))
    (ObjectProperty.fullyFaithfulι (C.Allowed S))

/-- All arrows of (11.10) between permitted endpoints occur in the local factor. -/
def scopedHomEquiv (a b : C.Scoped S) : (a ⟶ b) ≃ (a.obj ⟶ b.obj) :=
  (ObjectProperty.fullyFaithfulι (C.Allowed S)).homEquiv (X := a) (Y := b)

/-- Scope inclusion in (11.8) retains the full private coordinate and every vertex label. -/
abbrev widen (hST : S ⊆ T) : C.Scoped S ⥤ C.Scoped T :=
  ObjectProperty.ιOfLE (P := C.Allowed S) (P' := C.Allowed T) (C.allowed_mono hST)

/-- The local comparison used on overlaps in (11.8) is unchanged by widening. -/
theorem widen_hom (hST : S ⊆ T) {a b : C.Scoped S} (f : a ⟶ b) :
    ((C.widen hST).map f).hom = f.hom := rfl

end SHIGURE.Ariadne.Assembly.Chart
