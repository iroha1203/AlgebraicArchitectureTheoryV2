import Formal.SHIGURE.Part4.Ariadne.BinaryMove

/-! # A prescribed family of local comparisons in Theorem 11.6

## Implementation notes

Use actual local repairs and actual isomorphisms. The triple equation
is read in the original vertex kernels without transporting indices
along associativity of intersections. Repetitions of an index are
allowed, so the condition also tests the diagonal comparisons.
-/

noncomputable section
namespace SHIGURE.Ariadne.Strictify
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type o} {P : Closed K} {U : J → Closed K} {H : Frame K R} {L : Layout K}

/-- Local repairs and isomorphisms on every ordered overlap, before the triple test. -/
structure Family (H : Frame K R) (P : Closed K) (U : J → Closed K) where
  /-- An actual local repair on each piece. -/
  obj : ∀ i, LocalRepair H P (U i)
  /-- The specified identification, going from piece i to piece j. -/
  link : ∀ i j, (obj i).restrict ((U i).inter_left (U j)) ≅
    (obj j).restrict ((U i).inter_right (U j))

namespace Family
variable (T : Family H P U)

/-- The coordinate of the actual comparison at a shared vertex. -/
def entry (i j : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices) :
    R.A x := (T.link i j).hom.vertex.val ⟨x, hi, hj⟩

/-- The actual prescribed comparison acts by this coordinate. -/
theorem entry_spec (i j : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices) :
    R.vertical (T.entry i j x hi hj) = (T.link i j).hom.app ⟨x, hi, hj⟩ := rfl

/-- The triple cocycle condition of Theorem 11.6, in the common vertex kernel. -/
def Cocycle : Prop :=
  ∀ (i j k : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices)
    (hk : x ∈ (U k).vertices),
    T.entry i j x hi hj + T.entry j k x hj hk = T.entry i k x hi hk

end Family
end SHIGURE.Ariadne.Strictify
