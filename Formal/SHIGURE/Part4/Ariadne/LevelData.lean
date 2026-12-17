import Formal.SHIGURE.Part4.Ariadne.LevelRegion
import Formal.SHIGURE.Part4.Ariadne.ReassembleRegion

/-! # Coordinates for every level of an assembly in Theorem 11.7

## Implementation notes

The original leaves have names in J. At a given stage each leaf has a
current ancestor indexed by I. This retains disjointness of the sets of
leaves, without requiring disjointness of the underlying cell sets.
-/

noncomputable section
namespace SHIGURE.Ariadne.Level
open Assembly Recode Reassemble CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P : Type*}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (σ : J → I)

/-- The chart of each node is generated once, regardless of scope. -/
def nodes (i : I) : Chart k L H :=
  regionChart k lin L H e fin U {x | σ x = i}

/-- An entire level codes the actual repairs, including all their arrows. -/
def coding (S : Set L.Candidate) :
    Coding (Repair H L S) (Glue (nodes k lin L H e fin U σ) S) :=
  charts (nodes k lin L H e fin U σ) (outside U σ) (covers U σ h) S

/-- The other children of a parent are external to a particular child. -/
theorem siblings (r : I → P) (p : P) (i j : {i : I // r i = p}) (ne : j ≠ i) :
    (nodes k lin L H e fin U σ j.val).U.edges ⊆ (nodes k lin L H e fin U σ i.val).O :=
  outside U σ i.val j.val (fun eq => ne (Subtype.ext eq))

end SHIGURE.Ariadne.Level
