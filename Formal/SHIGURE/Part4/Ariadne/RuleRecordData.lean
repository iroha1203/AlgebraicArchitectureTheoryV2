import Formal.SHIGURE.Part4.Ariadne.ActionLawArrows

/-! # Raw records of the action rules in Proposition 11.5a

## Implementation notes

The source with empty active sorts, the regular target carriers, all external
groups, their actions, the identity translation of the signature, and the
unique empty state functions are prescribed throughout. Thus arbitrary
named functions suffice for the variable primitive data. A label is retained
as well. It can be trivial or specify an additional change of presentation.

On raw outputs the comparisons respect the reference maps on forbidden
edges as well as the actual operations. Between admissible outputs this
condition is automatic. Stating it on raw records makes admissibility
invariant even for comparison with an untested output.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}

/-- An output before testing the equivariance, face or pinning conditions. -/
structure Record (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s) where
  /-- A family of functions on the regular carriers. -/
  op : ActiveOps R.A
  /-- A presentation label retained by the record. -/
  label : W

/-- All comparisons of the original operations preserving the specified data. -/
structure Comparison (A B : Record H L S W) where
  /-- The entire map of the active carriers. -/
  raw : RegularMap R A.op B.op
  /-- Preserve the origin at each fixed vertex. -/
  pointed : raw.Pointed L
  /-- Preserve the reference operation on each forbidden candidate. -/
  reference : ∀ e : L.Candidate, e ∉ S → ∀ b,
    raw.app e.val.2.1 (R.edgeRho e.val b) = R.edgeRho e.val (raw.app e.val.1 b)

namespace Comparison
variable {A B C : Record H L S W}

/-- A comparison is determined by all its component functions. -/
theorem ext {f g : Comparison A B} (h : ∀ v b, f.raw.app v b = g.raw.app v b) : f = g := by
  have e : f.raw = g.raw := RegularMap.offset_injective (funext fun x => h x 0)
  cases f
  cases g
  cases e
  rfl

/-- Compare a record to itself by identity functions. -/
def identity (A : Record H L S W) : Comparison A A where
  raw := ⟨fun _ b => b, fun _ _ _ => rfl, fun _ _ => rfl⟩
  pointed _ _ := rfl
  reference _ _ _ := rfl

/-- Compose the actual functions on the active carriers. -/
def compose (f : Comparison A B) (g : Comparison B C) : Comparison A C where
  raw := {
    app v b := g.raw.app v (f.raw.app v b)
    equivariant _ _ _ := by rw [f.raw.equivariant, g.raw.equivariant]
    square _ _ := by rw [f.raw.square, g.raw.square]
  }
  pointed x hx := (congrArg (g.raw.app x) (f.pointed x hx)).trans (g.pointed x hx)
  reference e he b := (congrArg (g.raw.app e.val.2.1) (f.reference e he b)).trans
    (g.reference e he _)

end Comparison
end ActionRule
end SHIGURE.Ariadne
