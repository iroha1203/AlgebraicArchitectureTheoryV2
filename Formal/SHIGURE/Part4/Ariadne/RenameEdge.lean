import Formal.SHIGURE.Part4.Ariadne.RenameData
import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel
import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect

/-! # Transport of edge corrections in Theorem 11.9

## Implementation notes

Each correction belongs to the kernel at the target of its edge.
Use `Equiv.piCongr` to reindex this dependent family along the edge
bijection and conjugate each value. This keeps parallel edges distinct
and allows the two vertex types to differ.
-/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}

/-- Theorem 11.9. The presentation comparison gives a bijection on
all edge corrections, including the candidate values before restriction. -/
def corrections (C : Comparison H H') : R.C1 ≃ T.C1 :=
  Equiv.piCongr (W := fun a : Edge V => R.A a.2.1) (Z := fun b : Edge W => T.A b.2.1)
    C.names.edges fun a => (Conjugate.kernel R T (C.j a.2.1)).toEquiv

/-- Read `corrections` at a renamed edge using the target isomorphism
of Theorem 11.9. -/
theorem corrections_apply (C : Comparison H H') (h : R.C1) (a : Edge V) :
    corrections C h (C.names.edges a) = Conjugate.kernel R T (C.j a.2.1) (h a) :=
  Equiv.piCongr_apply_apply (W := fun a : Edge V => R.A a.2.1)
    (Z := fun b : Edge W => T.A b.2.1) C.names.edges
    (fun b => (Conjugate.kernel R T (C.j b.2.1)).toEquiv) h a

/-- Theorem 11.9. Compose the square for the reference edge with
the conjugation square to compare the actual corrected operations. -/
theorem adjusted (C : Comparison H H') (h : R.C1) (a : Edge V) :
    R.adjusted h a ≫ (C.j a.2.1).hom =
      (C.j a.1).hom ≫ T.adjusted (corrections C h) (C.names.edges a) := by
  change (R.base a ≫ R.act (h a)) ≫ (C.j a.2.1).hom =
    (C.j a.1).hom ≫ T.base (C.names.edges a) ≫ T.act (corrections C h (C.names.edges a))
  rw [corrections_apply, Category.assoc, ← Conjugate.act R T (C.j a.2.1) (h a),
    ← Category.assoc, C.valid.base a, Category.assoc]

end SHIGURE.Ariadne.Rename
