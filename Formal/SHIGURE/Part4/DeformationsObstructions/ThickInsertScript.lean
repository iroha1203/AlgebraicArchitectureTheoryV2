import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordReduce
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript

/-! # Inclusion of coefficient values along actual scripts (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

/-- Include a whole family of coefficient discrepancies. -/
def insertFaces (a : (P.tensor (Kernel π)).C2 K) : (P.extend B).C2 K :=
  fun i => insert π (P.A (K.tgt i)) (a i)

variable {p q : Path x y}

/-- Inclusion respects transport with either orientation. -/
theorem insert_weight (e : Step K.toFaces p q) (a : (P.tensor (Kernel π)).C2 K) :
    insert π (P.A y) ((P.tensor (Kernel π)).weight K e a) =
      (P.extend B).weight K e (P.insertFaces π K a) := by
  cases e with
  | positive i l r => exact P.insert_carry π r (a i)
  | negative i l r =>
    change insert π (P.A y) (-((P.tensor (Kernel π)).carry r (a i))) =
      -((P.extend B).carry r (insert π _ (a i)))
    rw [map_neg,P.insert_carry]

/-- Inclusion carries the signed sum along the script to the same sum over B. -/
theorem insert_replay (l : Script K.toFaces p q) (a : (P.tensor (Kernel π)).C2 K) :
    insert π (P.A y) ((P.tensor (Kernel π)).replay K l a) =
      (P.extend B).replay K l (P.insertFaces π K a) := by
  induction l with
  | nil => exact map_zero (insert π (P.A y))
  | cons l e ih =>
    change insert π (P.A y) ((P.tensor (Kernel π)).weight K e a +
      (P.tensor (Kernel π)).replay K l a) =
        (P.extend B).weight K e (P.insertFaces π K a) +
        (P.extend B).replay K l (P.insertFaces π K a)
    rw [map_add,P.insert_weight,ih]

/-- The two scripts in Lemma 11.3 give the same signed difference before
and after including the kernel coefficients of Section 12.4. -/
theorem insert_d2 (a : (P.tensor (Kernel π)).C2 K) (i : K.G) :
    insert π (P.A (K.finish i)) ((P.tensor (Kernel π)).d2 K a i) =
      (P.extend B).d2 K (P.insertFaces π K a) i := by
  change insert π (P.A (K.finish i)) ((P.tensor (Kernel π)).replay K (K.upper i) a -
    (P.tensor (Kernel π)).replay K (K.lower i) a) = _
  rw [map_sub,P.insert_replay,P.insert_replay]
  rfl

end Core

end SHIGURE.AffineReduction
