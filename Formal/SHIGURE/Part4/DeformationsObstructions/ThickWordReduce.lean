import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWord
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReduces

/-! # Restriction of the full path to the smaller algebra -/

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

/-- A reduction on every edge is a reduction on each composite map. -/
theorem reduce_word (g : P.Family B) (f : P.Family R)
    (h : ∀ e, Reduces π (P.ρ e) (g e) (f e)) (p : Path x y) (a : B ⊗[k] P.A x) :
    reduce π (P.A y) (P.word B g p a) = P.word R f p (reduce π (P.A x) a) := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    change reduce π _ ((g ⟨y,z,e⟩).val (P.word B g p a)) =
      (f ⟨y,z,e⟩).val (P.word R f p _)
    rw [h ⟨y,z,e⟩ _,ih]

/-- A transported vector and its reduction follow the same suffix. -/
theorem reduce_carry (p : Path x y) (a : B ⊗[k] P.A x) :
    reduce π (P.A y) ((P.extend B).carry p a) =
      (P.extend R).carry p (reduce π (P.A x) a) := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    exact (reduce_core π (P.ρ ⟨y,z,e⟩) ((P.extend B).carry p a)).trans
      (congrArg ((P.extend R).ρ ⟨y,z,e⟩) ih)

/-- Translation by a coefficient commutes with the whole path transport. -/
theorem insert_carry (p : Path x y) (a : P.A x ⊗[k] Kernel π) :
    insert π (P.A y) ((P.tensor (Kernel π)).carry p a) =
      (P.extend B).carry p (insert π (P.A x) a) := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    exact (insert_core π (P.ρ ⟨y,z,e⟩) ((P.tensor (Kernel π)).carry p a)).trans
      (congrArg ((P.extend B).ρ ⟨y,z,e⟩) ih)

end Core

end SHIGURE.AffineReduction
