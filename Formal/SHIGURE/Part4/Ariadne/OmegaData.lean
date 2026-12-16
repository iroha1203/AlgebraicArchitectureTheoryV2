import Formal.SHIGURE.Part4.Ariadne.ConnectData
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The two sides of the obstruction isomorphism of Theorem 11.6

## Implementation notes

Take the sum of the two restriction images in degree one. Keeping
the two degree-two restrictions separate in the target makes the
simultaneous vanishing condition explicit, independently of the
categorical biproduct chosen for the exact sequence.
-/

noncomputable section
namespace SHIGURE.Ariadne.Omega
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect HomologicalComplex
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

variable (P U W : Closed K) (H : Frame K R)

/-- The subgroup by which we divide in (11.7). -/
def changes : AddSubgroup ((complex P (U.inter W) H).homology 1) :=
  (homologyMap (Mayer.left P U W H) 1).hom.range ⊔
    (homologyMap (Mayer.right P U W H) 1).hom.range

/-- The obstruction group in (11.7). -/
abbrev ObstructionGroup := ((complex P (U.inter W) H).homology 1) ⧸ changes P U W H

/-- Restrict a global degree-two class to both pieces. -/
def restrictions : (P.relative H).homology 2 →+
    ((complex P U H).homology 2 × (complex P W H).homology 2) :=
  (homologyMap (toPiece P U H) 2).hom.prod (homologyMap (toPiece P W H) 2).hom

/-- The projection to the quotient used for comparing different local choices. -/
def project : (complex P (U.inter W) H).homology 1 →+ ObstructionGroup P U W H :=
  QuotientAddGroup.mk' _

end SHIGURE.Ariadne.Omega
