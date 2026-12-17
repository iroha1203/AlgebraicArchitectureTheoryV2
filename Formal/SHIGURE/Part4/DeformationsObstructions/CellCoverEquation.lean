import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMarked
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasEquation

/-! # Equation (12.3) for the original projection kernels -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

open LocalKernel
variable [Finite I] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  (P : Closed K) {R : Selection p q X} (H : Frame K R)
variable [LinearOrder I] (h : Closed.Covers U)
open HomologicalComplex Recovery
variable (e : P.Fixed H) (a : H.Coherent)

/-- The closed presentation on the indicated overlap. -/
abbrev patch {d : ℕ} (b : Simplex I d) := part U (overlap (sets U) b)

/-- Deleting an index enlarges the presentation. -/
theorem inside {d : ℕ} (b : Simplex I (d+1)) (k : Fin (d+2)) :
    (patch U b).Sub (patch U (Cech.face b k)) := inclusion U (face_le _ _ _)

/-- In order, the local repair equations, the changes on double overlaps,
and addition of the actual vertex labels on triple overlaps. -/
theorem equation
    (b : ∀ s : Simplex I 1, C0 P (patch U s) R)
    (x : ∀ s : Simplex I 0, C1 P (patch U s) R) :
    (atlas U P H).grid.total.d 1 2 ((fun s => ULift.up (b s)),fun s => ULift.up (x s)) =
      - (atlas U P H).compare.f 2 (residual P H e) ↔
      (∀ s, d1 P (patch U s) R (x s) = - LocalKernel.defect P (patch U s) H e) ∧
      (∀ s, res1 P R (inside U s 0) (x (Cech.face s 0)) -
        res1 P R (inside U s 1) (x (Cech.face s 1)) = d0 P (patch U s) R (b s)) ∧
      (∀ s : Simplex I 2, res0 P R (inside U s 2) (b (Cech.face s 2)) +
        res0 P R (inside U s 0) (b (Cech.face s 0)) =
        res0 P R (inside U s 1) (b (Cech.face s 1))) := by
  refine ((atlas U P H).equation _ _ _).trans ?_
  refine and_congr (forall_congr' fun s => ?_)
    (and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => ?_))
  · rw [show ((atlas U P H).pieces.obj (op (overlap (sets U) s))).d 1 2 =
      maps P (patch U s) R 1 from complex_d P (patch U s) H 1]
    exact ULift.up.injEq _ _ |>.to_iff
  · rw [show ((atlas U P H).pieces.obj (op (overlap (sets U) s))).d 0 1 =
      maps P (patch U s) R 0 from complex_d P (patch U s) H 0]
    exact ULift.up.injEq _ _ |>.to_iff
  · exact ULift.up.injEq _ _ |>.to_iff



end SHIGURE.Ariadne.CellCover
