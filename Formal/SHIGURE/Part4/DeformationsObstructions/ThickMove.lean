import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSource

/-! # Corrections on the full family of reference edges (Section 12.4) -/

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

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable [∀ x, Module.Free k (P.A x)]

/-- Actual maps after the edge translations, with no law imposed. -/
def changeBy (h : (P.tensor (Kernel π)).Values) : P.Family B :=
  fun e => (move π (S.lift e) (h e)).val

/-- The corrected maps have the same reduction on every input. -/
theorem changes_over (h : (P.tensor (Kernel π)).Values) (e : Edge V) :
    Reduces π (P.ρ e) (S.changeBy h e) (S.original e) := (move π (S.lift e) (h e)).property

/-- The zero correction gives back every actual edge. -/
theorem change_zero : S.changeBy 0 = S.family := by
  funext e
  apply (translation (P.ρ e) B).injective
  exact (move_zero π (S.lift e) 0).trans (by rw [map_zero,zero_add]; rfl)

/-- The path calculation of Lemma 11.3 propagates the prescribed changes of
Section 12.4 through every path, with values in the reduction kernel. -/
theorem change_word (h : (P.tensor (Kernel π)).Values) (p : Path x y) (a : B ⊗[k] P.A x) :
    P.word B (S.changeBy h) p a = insert π (P.A y) ((P.tensor (Kernel π)).accumulate h p) +
      P.word B S.family p a := by
  induction p with
  | nil =>
    change a = insert π _ 0 + a
    rw [map_zero,zero_add]
  | @cons y z p e ih =>
    let i : Edge V := ⟨y,z,e⟩
    change (move π (S.lift i) (h i)).val.val (P.word B (S.changeBy h) p a) =
      insert π (P.A z) ((P.ρ i).rTensor _ ((P.tensor (Kernel π)).accumulate h p) + h i) +
        (S.lift i).val.val (P.word B S.family p a)
    rw [move_apply,ih,apply_eq (P.ρ i) B _ (_ + _),map_add,map_add,
      insert_core,apply_eq (P.ρ i) B _ (P.word B S.family p a),add_assoc,add_assoc,
      add_left_comm]

end Source
end Core

end SHIGURE.AffineReduction
