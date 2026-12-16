import Formal.SHIGURE.Part4.Ariadne.ScopeNaturality
import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect

/-! # Independent repairs and reidentifications in Definition 11.4

## Implementation notes

Keep both the chosen automorphisms and the operations, with a proof
of the factorization. The face law and the two constraints on actual
operations are imposed before the choice of additive coordinates.
A reidentification is a family of vertical automorphisms for the
first projection. The equivalence to the kernel in the tower is
given by `verticalEquivKer`. The commuting square is equivalent to
the conjugation formula since each component is invertible.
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

/-- Repair by actual lifts, with the three conditions of Definition 11.4. -/
structure Repair (H : Frame K R) (L : Layout K) (S : Set L.Candidate) where
  /-- The chosen lift of each core reselection. -/
  lift : ∀ e : Edge V, Vertical (p ⋙ q) (X e.2.1)
  /-- The actual operations. -/
  op : Operations X
  /-- Each lift has the required projection. -/
  over : ∀ e, projection p q _ (lift e) = R.core e
  /-- Apply the lift to the original operation. -/
  factor : ∀ e, op e = R.original e ≫ arrow (lift e)
  /-- The actual operations obey the designated comparisons. -/
  face : ∀ f, Operations.path op (K.left f) ≫ arrow (H.compare f) =
    Operations.path op (K.right f)
  /-- Preserve the reference operations on the fixed part. -/
  fixed : ∀ e ∈ L.P.edges, op e = R.base e
  /-- Preserve the forbidden candidate operations. -/
  forbidden : ∀ e : L.Candidate, e ∉ S → op e.val = R.base e.val

/-- Actual reidentifications, with both endpoints already satisfying
all three constraints on repairs. -/
structure Reident (A B : Repair H L S) where
  /-- The vertical automorphism at each vertex. -/
  app : ∀ x, Vertical p (X x)
  /-- The prescribed identification on the fixed vertices. -/
  fixed : ∀ x ∈ L.P.vertices, app x = 1
  /-- The commuting square on each edge, including the forbidden ones. -/
  square : ∀ e : Edge V, A.op e ≫ arrow (app e.2.1) = arrow (app e.1) ≫ B.op e

end SHIGURE.Ariadne
