import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # Strict compatibility on edges and on vertices in Theorem 11.7

## Implementation notes

The object predicate uses only the public entries. The arrow predicate
uses the original vertex labels, even on isolated vertices. Imposing the
permission test on objects alone gives the full subcategory on each
member before the compatibility conditions are applied.
-/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable (C : J → Chart k L H)

/-- The public values agree on every shared edge, without a change of gauge. -/
def Agree (p : ∀ i, (C i).Obj) : Prop :=
  ∀ i j (d : Edge V) (hi : d ∈ (C i).U.edges) (hj : d ∈ (C j).U.edges),
    (C i).value (p i) ⟨d, hi⟩ = (C j).value (p j) ⟨d, hj⟩

/-- Strict composition at scope S in (11.8). -/
@[ext]
structure Glue (S : Set L.Candidate) where
  /-- Each point consists of a public value and the full private coordinate. -/
  point : ∀ i, (C i).Obj
  /-- Every forbidden candidate has zero public correction. -/
  allowed : ∀ i, (C i).Allowed S (point i)
  /-- Agreement is literal equality of the public entries. -/
  agree : Agree C point

variable {C} {S : Set L.Candidate} {a b : Glue C S}

/-- A family of comparisons must retain the same label on every shared vertex. -/
def Match (f : ∀ i, a.point i ⟶ b.point i) : Prop :=
  ∀ i j (x : V) (hi : x ∈ (C i).U.vertices) (hj : x ∈ (C j).U.vertices),
    (label (f i)).val ⟨x, hi⟩ = (label (f j)).val ⟨x, hj⟩

/-- The morphisms in (11.8), without quotienting by the vertex action. -/
structure Arrow (p q : Glue C S) where
  /-- A local comparison on each member. -/
  part : ∀ i, p.point i ⟶ q.point i
  /-- Each vertex has a unique value. -/
  agree : Match (a := p) (b := q) part

end SHIGURE.Ariadne.Assembly
