import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSource
import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed

/-! # The prescribed family is defined only on the fixed edges (Section 12.4) -/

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

variable (U : Closed K) (f : P.Family R)

/-- Only the fixed edges carry prescribed lifts. -/
abbrev Prescribed := ∀ e : U.edges, Fiber π (P.ρ e.val) (f e.val)

/-- Compose the specified maps along a path inside the fixed part. -/
def inside (a : P.Prescribed π K U f) {x : V} :
    ∀ {y : V} (p : Path x y), Along U.edges p →
      ((B ⊗[k] P.A x) →ᵃ[B] (B ⊗[k] P.A y))
  | _, .nil, _ => AffineMap.id _ _
  | _, .cons p e, h =>
    (a ⟨⟨_,_,e⟩,h.2⟩).val.val.comp (inside a p h.1)

/-- The prescribed maps satisfy the laws on every retained face. -/
def FixedLaw (c : (P.extend B).C2 K) (a : P.Prescribed π K U f) : Prop :=
  ∀ i (hi : i ∈ U.faces) x,
    c i + P.inside π K U f a (K.left i) (U.face i hi).2.2.1 x =
      P.inside π K U f a (K.right i) (U.face i hi).2.2.2 x

/-- Any extension of the fixed operations gives the prescribed composition. -/
theorem word_inside (a : P.Prescribed π K U f) (g : P.Family B)
    (e : ∀ i : U.edges, g i.val = (a i).val) (p : Path x y) (h : Along U.edges p) :
    P.word B g p = P.inside π K U f a p h := by
  induction p with
  | nil => rfl
  | @cons y z p b ih =>
    change (g ⟨y,z,b⟩).val.comp (P.word B g p) = _
    rw [e ⟨⟨y,z,b⟩,h.2⟩,ih h.1]
    rfl

end Core

end SHIGURE.AffineReduction
