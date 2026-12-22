import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRecords

/-! # Complete records with chosen intersections (Example 22.2b)

## Implementation notes

A presentation by common refinements has an additional operation on all
context triples. Its graph is read after the context and cover rows.
We retain this choice even on triples outside any cover. For contexts
ordered by refinement the same reconstruction gives the usual pullbacks.
Parallel arrows in general context categories need no thinness assumption
for the separate specified-diagram presentation in `Record`.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- Six-layer records in the presentation by a selected common-refinement operation. -/
structure Refined (m : Mode) (glue : Bool) (L : Type u) where
  /-- The primitive six layers and their tests. -/
  basic : Record.{u,v} m glue L
  /-- Chosen overlap names for all base and patch names. -/
  rule : Overlap.Rule basic.names.Ctx
  /-- The selected operation supplies the specified intersections. -/
  valid : Overlap.Valid basic.data.coverage rule

namespace Refined

variable {m : Mode} {glue : Bool} {L : Type u}

/-- Independent readings of the complete record followed by the selected graph. -/
def rows (m : Mode) (glue : Bool) (L : Type u) : Rows (Refined.{u,v} m glue L) :=
  ((Record.rows.{u,v} m glue L).next
    (V := fun X => {r : Overlap.Rule X.names.Ctx // Overlap.Valid X.data.coverage r})
    (fun X => Overlap.rows X.data.coverage)).pack
    { toFun := fun p => ⟨p.1, p.2.val, p.2.property⟩
      invFun := fun X => ⟨X.basic, X.rule, X.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Recovery of a queried candidate on any triple, including one outside all diagrams. -/
theorem candidate_iff (t : (rows.{u,v} m glue L).Data)
    (b x y z : ((Record.rows m glue L).assemble t.1).names.Ctx) :
    t.2.val.graph () (b, x, y) z ↔ ((rows m glue L).assemble t).rule (b, x, y) = z :=
  Overlap.candidate_iff _ _ b x y z

/-- A chosen pair is the actual value of the reconstructed rule. -/
theorem pair (X : Refined.{u,v} m glue L) (p : Cover X.basic.names.Arrow)
    (hp : X.basic.data.coverage.chosen p) (i j : p.Index) :
    p.pair i j = X.rule (p.root, p.piece i, p.piece j) :=
  X.valid.pair p hp i j

/-- In a context preorder the comparison to a specified pair exists uniquely
and composes to the given arrows, with no additional lift in the input. -/
theorem unique_lift (X : Refined.{u,v} m glue L)
    [∀ a b, Subsingleton (X.basic.names.Arrow a b)]
    {p : Cover X.basic.names.Arrow} (hp : X.basic.data.coverage.chosen p)
    {i j : p.Index} {z : X.basic.names.Ctx}
    (l : X.basic.names.Arrow z (p.piece i)) (r : X.basic.names.Arrow z (p.piece j)) :
    ∃! a : X.basic.names.Arrow z (p.pair i j),
      X.basic.data.context.compose.mul a (p.left i j) = l ∧
      X.basic.data.context.compose.mul a (p.right i j) = r :=
  X.valid.unique_lift X.basic.data.context.compose hp l r

/-- The triple has precisely the same common refinements as the iterated intersection. -/
theorem triple_iff (X : Refined.{u,v} m glue L)
    {p : Cover X.basic.names.Arrow} (hp : X.basic.data.coverage.chosen p)
    (i j k : p.Index) (z : X.basic.names.Ctx) :
    Nonempty (X.basic.names.Arrow z (p.triple i j k)) ↔
      Nonempty (X.basic.names.Arrow z (X.rule (p.root, p.pair i j, p.piece k))) :=
  X.valid.triple_iff X.basic.data.context.compose hp i j k z

end Refined

end SHIGURE.Reconstruction.Geometry
