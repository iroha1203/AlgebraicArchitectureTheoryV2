import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCore

/-! # Composing the actual affine maps of Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}

variable (T : Type u) [CommRing T] [Algebra k T]

/-- The input on all named edges before imposing any relations. -/
abbrev Family := ∀ e : Edge V, Operation (P.ρ e) T

/-- Read every edge at zero. -/
def values (f : P.Family T) : (P.extend T).Values := fun e => (f e).val 0

/-- Compose the given affine maps in travel order on the extended modules. -/
def word (f : P.Family T) {x : V} :
    ∀ {y : V}, Path x y → ((T ⊗[k] P.A x) →ᵃ[T] (T ⊗[k] P.A y))
  | _, .nil => AffineMap.id _ _
  | _, .cons a e => (f ⟨_,_,e⟩).val.comp (word f a)

/-- Evaluation splits into linear transport and the accumulated translations. -/
theorem word_apply (f : P.Family T) (p : Path x y) (b : T ⊗[k] P.A x) :
    P.word T f p b = (P.extend T).carry p b +
      (P.extend T).accumulate (P.values T f) p := by
  induction p with
  | nil => exact (add_zero b).symm
  | @cons y z p e ih =>
    change (f ⟨y,z,e⟩).val (P.word T f p b) = _
    rw [apply_eq,ih,map_add,add_assoc]
    rfl

/-- No choice of coordinates is needed to compute the accumulated constant. -/
theorem word_zero (f : P.Family T) (p : Path x y) :
    P.word T f p 0 = (P.extend T).accumulate (P.values T f) p := by
  rw [word_apply,map_zero,zero_add]

end Core

end SHIGURE.AffineReduction
