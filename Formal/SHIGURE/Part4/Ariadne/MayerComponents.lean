import Formal.SHIGURE.Part4.Ariadne.MayerData
import Formal.SHIGURE.Part4.Ariadne.MayerCoordinates

/-! # Component formulas for both maps in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.Mayer
open CategoryTheory Quiver Limits LocalKernel
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- The biproduct coordinates on the pair of restrictions. -/
theorem pair_apply (n : ℕ) (x : (P.relative H).X n) :
    coordinates (complex P U H) (complex P W H) n ((Mayer.pair P U W H).f n x) =
      ((toPiece P U H).f n x, (toPiece P W H).f n x) := by
  apply Prod.ext
  · rw [coordinates_fst]
    change ((Mayer.pair P U W H ≫ biprod.fst).f n) x = _
    rw [Mayer.pair, biprod.lift_fst]
  · rw [coordinates_snd]
    change ((Mayer.pair P U W H ≫ biprod.snd).f n) x = _
    rw [Mayer.pair, biprod.lift_snd]

/-- The signed difference after taking biproduct coordinates. -/
theorem difference_apply (n : ℕ) (x : ((complex P U H ⊞ complex P W H).X n)) :
    (difference P U W H).f n x =
      (left P U W H).f n (coordinates (complex P U H) (complex P W H) n x).1 -
      (right P U W H).f n (coordinates (complex P U H) (complex P W H) n x).2 := by
  rw [coordinates_fst, coordinates_snd]
  rfl

/-- Evaluation at one degree, with the maps from the sequence itself. -/
abbrev atDegree (n : ℕ) : ShortComplex Ab.{max u v s r t} :=
  (sequence P U W H).map (HomologicalComplex.eval _ _ n)

end SHIGURE.Ariadne.Mayer
