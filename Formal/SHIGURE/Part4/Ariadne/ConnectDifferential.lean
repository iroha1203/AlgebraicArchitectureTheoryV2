import Formal.SHIGURE.Part4.Ariadne.ConnectData

/-! # The differential of the lift in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Connect
open CategoryTheory Quiver Limits LocalKernel Mayer Gap
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Both projections in the coordinates of (11.6) are cochain maps. -/
theorem coordinates_d (C D : CochainComplex Ab.{o} ℕ) (i j : ℕ) (x : (C ⊞ D).X i) :
    coordinates C D j ((C ⊞ D).d i j x) =
      (C.d i j (coordinates C D i x).1, D.d i j (coordinates C D i x).2) := by
  apply Prod.ext
  · exact congrArg (fun f : (C ⊞ D).X i ⟶ C.X j => f x)
      ((biprod.fst : C ⊞ D ⟶ C).comm i j).symm
  · exact congrArg (fun f : (C ⊞ D).X i ⟶ D.X j => f x)
      ((biprod.snd : C ⊞ D ⟶ D).comm i j).symm

/-- The local repair equation gives the positive restricted defect in (11.6)
when the correction is negated and the reference is fixed on `P`. -/
theorem piece_d (A : LocalRepair H P U) (e : P.Fixed H) :
    (toPiece P U H).f 2 (ULift.up (P.defect H e)) =
      (complex P U H).d 1 2 (ULift.up (-A.solve.h)) := by
  have h : LocalKernel.defect P U H e = LocalKernel.d1 P U R (-A.solve.h) := by
    rw [map_neg, A.solve.relative e, neg_neg]
  rw [complex_d P U H 1]
  exact congrArg ULift.up h

/-- In Theorem 11.6 the differential of `negativePair` is the image of
the global defect, fixing the sign of the connecting homomorphism. -/
theorem lift_d (A : LocalRepair H P U) (B : LocalRepair H P W) (e : P.Fixed H) :
    (Mayer.pair P U W H).f 2 (ULift.up (P.defect H e)) =
      (complex P U H ⊞ complex P W H).d 1 2 (negativePair A B) := by
  apply (coordinates (complex P U H) (complex P W H) 2).injective
  rw [pair_apply, coordinates_d, negativePair_coordinates]
  exact Prod.ext (piece_d A e) (piece_d B e)

end SHIGURE.Ariadne.Connect
