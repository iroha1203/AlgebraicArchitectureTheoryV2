import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAlignment
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFiberIso

/-! # Reading the face defect in the actual kernel (Section 12.4) -/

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

/-- Reduce the fixed comparison translations, keeping their targets. -/
def lower (c : (P.extend B).C2 K) : (P.extend R).C2 K :=
  fun i => reduce π (P.A (K.tgt i)) (c i)

/-- The uncorrected family has the given reduction edge by edge.
The actual law is required only of the reduced family. -/
structure Source (c : (P.extend B).C2 K) where
  /-- The original operation over the smaller ring. -/
  original : P.Family R
  /-- Section 12.4 assumes the law only over the smaller algebra, with the reduced comparisons. -/
  law : P.Law K R (P.lower π K c) original
  /-- Reference lifts, without imposing any face equations. -/
  lift : ∀ e, Fiber π (P.ρ e) (original e)

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)

/-- Underlying maps of the chosen lifts. -/
def family : P.Family B := fun e => (S.lift e).val

/-- Reduction kills the uncorrected residual by the original face law. -/
theorem reduced (i : K.F) :
    reduce π (P.A (K.tgt i)) (P.residual K B c S.family i) = 0 := by
  have red (e : Edge V) : Reduces π (P.ρ e) (S.family e) (S.original e) := (S.lift e).property
  rw [residual_apply,map_sub,map_add,P.reduce_word π _ _ red,P.reduce_word π _ _ red]
  exact sub_eq_zero.mpr (S.law i _)

variable [∀ x, Module.Free k (P.A x)]

/-- The defect δ with values in the coefficient module M. -/
def defect : (P.tensor (Kernel π)).C2 K :=
  fun i => (kernelIso π (P.A (K.tgt i))).symm ⟨_,S.reduced i⟩

/-- The original (unreduced) residual is recovered on every face. -/
theorem defect_apply (i : K.F) :
    insert π (P.A (K.tgt i)) (S.defect i) = P.residual K B c S.family i :=
  congrArg Subtype.val ((kernelIso π _).apply_symm_apply ⟨_,S.reduced i⟩)

end Source
end Core

end SHIGURE.AffineReduction
