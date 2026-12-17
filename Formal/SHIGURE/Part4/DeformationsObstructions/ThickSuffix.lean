import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWord

/-! # Transporting an actual comparison through a suffix in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}

variable (T : Type u) [CommRing T] [Algebra k T] (f : P.Family T)

/-- Every actual composite is bijective because its linear part is invertible. -/
theorem word_bijective (p : Path x y) : Function.Bijective (P.word T f p) := by
  constructor
  · intro a b h
    rw [word_apply,word_apply] at h
    exact ((P.extend T).carry p).injective (add_right_cancel h)
  · intro b
    refine ⟨((P.extend T).carry p).symm
      (b - (P.extend T).accumulate (P.values T f) p),?_⟩
    rw [word_apply,LinearEquiv.apply_symm_apply,sub_add_cancel]

/-- Retain the original affine map when taking its inverse. -/
def equivalence (p : Path x y) : (T ⊗[k] P.A x) ≃ᵃ[T] (T ⊗[k] P.A y) :=
  AffineEquiv.ofBijective (P.word_bijective T f p)

/-- Conjugate the specified translation by the entire actual suffix. -/
def suffix (p : Path x y) (b : T ⊗[k] P.A x) : (T ⊗[k] P.A y) ≃ᵃ[T] (T ⊗[k] P.A y) :=
  ((P.equivalence T f p).symm.trans (AffineEquiv.constVAdd T _ b)).trans
    (P.equivalence T f p)

/-- The translation of the suffix itself cancels in conjugation. -/
theorem suffix_apply (p : Path x y) (b : T ⊗[k] P.A x) (a : T ⊗[k] P.A y) :
    P.suffix T f p b a = (P.extend T).carry p b + a := by
  obtain ⟨z,rfl⟩ := (P.equivalence T f p).surjective a
  change P.word T f p (b + (P.equivalence T f p).symm (P.equivalence T f p z)) =
    _ + P.word T f p z
  rw [AffineEquiv.symm_apply_apply,word_apply,map_add,word_apply,add_assoc]

end Core

end SHIGURE.AffineReduction
