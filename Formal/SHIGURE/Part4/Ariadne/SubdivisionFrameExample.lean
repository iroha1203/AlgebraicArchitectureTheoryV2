import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameFixed
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ScopeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFramePaste
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorLoop
import Formal.SHIGURE.Part4.Ariadne.PastingExample

/-! # Testing fixed laws on a split loop in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

open ReferenceExample CellExample

/-- Split the second named loop, retaining the comparison g.
Every nonidentity comparison still violates the fixed law, and
the identity still satisfies it. -/
theorem test_fixed (G : Type w) [CommGroup G] (g : G) :
    (part (loop true) CellExample.boundary).Fixed
      ((unitFactor (ReferenceExample.frame g) (loop true)).frame (ReferenceExample.frame g)) ↔
        g = 1 :=
  ((unitFactor (ReferenceExample.frame g) (loop true)).fixed_iff
    (ReferenceExample.frame g) CellExample.boundary).trans (fixed_test g)

/-- Split the suffix as two inverse loops. The one-step comparison
against the empty script still detects the given automorphism. -/
theorem test_coherent {G : Type w} [CommGroup G] (a g : G) :
    ((Loop.split a (loop true)).frame (test g)).Coherent ↔ g = 1 :=
  ((Loop.split a (loop true)).coherent_iff (test g)).trans (coherent_single g)

/-- The same subdivision preserves a coherent round trip even when
its face defect is nonzero. -/
theorem round_nonzero {G : Type w} [CommGroup G] (a g : G) (h : g ≠ 1) :
    let F := Loop.split a (loop true)
    (F.frame (ReferenceExample.frame g)).Coherent ∧
      (F.frame (ReferenceExample.frame g)).delta (.inl ()) ≠ 0 := by
  intro F
  refine ⟨(F.coherent_iff _).mpr (round_trip g), ?_⟩
  rw [F.delta_eq]
  exact (closed_nonzero g h).2

end SHIGURE.Ariadne.Subdivision
