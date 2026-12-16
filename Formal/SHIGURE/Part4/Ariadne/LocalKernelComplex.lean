import Formal.SHIGURE.Part4.Ariadne.LocalKernelData

/-! # The complex on a closed piece in (11.6)

Use the same universe lifts and trivial tail as the global relative
complex. In each degree restriction is still projection by cell name.
-/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} (P U : Closed K) (R : Selection p q X)

/-- Restricting the global differential in degree 0 gives the local one. -/
theorem d0_cut (a : P.rel0 R) :
    d0 P U R (cut0 P U R a) = cut1 P U R (P.rd0 R a) :=
  Subtype.ext (U.d0_cut R a.val)

/-- Restricting the global differential in degree 1 gives the local one. -/
theorem d1_cut (a : P.rel1 R) :
    d1 P U R (cut1 P U R a) = cut2 P U R (P.rd1 R a) :=
  Subtype.ext (U.d1_cut R a.val)

/-- Restricting the global differential in degree 2 gives the local one. -/
theorem d2_cut (a : P.rel2 R) :
    d2 P U R (cut2 P U R a) = cut3 P U R (P.rd2 R a) :=
  Subtype.ext (U.d2_cut R a.val)

/-- All relative groups of the piece in a common universe. -/
abbrev terms := Four.obj (C0 P U R) (C1 P U R) (C2 P U R) (C3 P U R)

/-- Differentials in the common universe, including all higher degrees. -/
abbrev maps := Four.diff (d0 P U R) (d1 P U R) (d2 P U R)

variable {R} (H : Frame K R)

include H in
/-- The local vertex differential lands in the local edge cycles. -/
theorem d1_d0 (b : C0 P U R) : d1 P U R (d0 P U R b) = 0 :=
  Subtype.ext (U.d1_d0 H b.val)

include H in
/-- The local edge differential lands in the local face cycles. -/
theorem d2_d1 (a : C1 P U R) : d2 P U R (d1 P U R a) = 0 :=
  Subtype.ext (U.d2_d1 H a.val)

/-- The complex of the pair consisting of the piece and its fixed part. -/
def complex : CochainComplex Ab.{max u v s r t} ℕ :=
  Four.bundle (d0 P U R) (d1 P U R) (d2 P U R) (d1_d0 P U H) (d2_d1 P U H)

/-- Read each native differential, including the trivial tail. -/
theorem complex_d (n : ℕ) : (complex P U H).d n (n + 1) = maps P U R n :=
  Four.bundle_d _ _ _ _ _ n

end SHIGURE.Ariadne.LocalKernel
