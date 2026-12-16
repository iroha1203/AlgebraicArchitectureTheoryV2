import Formal.SHIGURE.Part4.Ariadne.ScopeFour
import Formal.SHIGURE.Part4.Ariadne.ScopeNaturality

/-! # Relative and scoped cochain complexes in Construction 11.2 and (11.4)

## Implementation notes

Use the same universe transport for both complexes. The terms are
the restriction kernels or the actual subgroups of (11.4), transported
only via the canonical lift. The differential comparison in every
degree is the mathlib formula for `CochainComplex.of`.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells.{u,v,s,r} V}
variable {R : Selection p q X}

namespace Closed
variable (P : Closed K) (H : Frame K R)

/-- The native complex on the four kernels of restriction. -/
def relative : CochainComplex Ab.{max u v s r t} ℕ :=
  Four.bundle (P.rd0 R) (P.rd1 R) (P.rd2 R) (P.rd1_rd0 H) (P.rd2_rd1 H)

/-- All three native differentials agree with restriction of the original maps. -/
theorem relative_d (n : ℕ) : (P.relative H).d n (n + 1) =
    Four.diff (P.rd0 R) (P.rd1 R) (P.rd2 R) n :=
  Four.bundle_d _ _ _ _ _ n

end Closed

namespace Layout
variable (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

/-- The native complex on the precise subgroups of (11.4). -/
def scopedComplex : CochainComplex Ab.{max u v s r t} ℕ :=
  Four.bundle (L.d0 R S) (L.d1 R S) (L.d2 R) (L.d1_d0 S H) (L.d2_d1 S H)

/-- The comparison also covers the zero tail. -/
theorem scoped_d (n : ℕ) : (L.scopedComplex H S).d n (n + 1) =
    Four.diff (L.d0 R S) (L.d1 R S) (L.d2 R) n :=
  Four.bundle_d _ _ _ _ _ n

end Layout
end SHIGURE.Ariadne
