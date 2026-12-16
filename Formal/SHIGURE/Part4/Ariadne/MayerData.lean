import Formal.SHIGURE.Part4.Ariadne.LocalKernelRestriction
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # The two cochain maps of (11.6)

## Implementation notes

Use the native biproduct so its maps also act on the long exact
sequence. The sign on the second projection is fixed here before
computing any connecting class.
-/

noncomputable section
namespace SHIGURE.Ariadne.Mayer
open CategoryTheory Quiver Limits LocalKernel
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- The two closed pieces as a family indexed by two names. -/
def pieces (U W : Closed K) (b : Bool) : Closed K := if b then U else W

/-- Restriction of the global complex to both pieces. -/
def pair : P.relative H ⟶ complex P U H ⊞ complex P W H :=
  biprod.lift (toPiece P U H) (toPiece P W H)

/-- Restriction from the first piece to the intersection. -/
abbrev left : complex P U H ⟶ complex P (U.inter W) H :=
  restriction P H (U.inter_left W)

/-- Restriction from the second piece to the intersection. -/
abbrev right : complex P W H ⟶ complex P (U.inter W) H :=
  restriction P H (U.inter_right W)

/-- The first restriction minus the second one. -/
def difference : complex P U H ⊞ complex P W H ⟶ complex P (U.inter W) H :=
  biprod.fst ≫ left P U W H - biprod.snd ≫ right P U W H

/-- Both routes to the overlap are restriction from the ambient pair. -/
theorem pair_difference : pair P U W H ≫ difference P U W H = 0 := by
  rw [pair, difference, Preadditive.comp_sub, ← Category.assoc, ← Category.assoc,
    biprod.lift_fst, biprod.lift_snd, left, right, toPiece_comp, toPiece_comp, sub_self]

/-- The short complex of cochain complexes in (11.6). -/
def sequence : ShortComplex (CochainComplex Ab.{max u v s r t} ℕ) :=
  ShortComplex.mk _ _ (pair_difference P U W H)

end SHIGURE.Ariadne.Mayer
