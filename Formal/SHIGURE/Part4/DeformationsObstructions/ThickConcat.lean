import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWord

/-! # Concatenating the paths in Section 12.4

The fixed linear cores and edge translations suffice for the composition
formulas, before imposing the face equations. In `p.comp q` the path `p`
is traversed first, so `q` transports the translation contributed by `p`.
-/

namespace SHIGURE.AffineReduction.Core
open Quiver
universe u v w t
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
  (P : Core.{u,v,w,t} k V) {x y z : V}

/-- The fixed linear cores of Section 12.4 act in travel order under `carry`. -/
theorem carry_comp (p : Path x y) (q : Path y z) (a : P.A x) :
    P.carry (p.comp q) a = P.carry q (P.carry p a) := by
  induction q with
  | nil => rfl
  | @cons v w q e ih => exact congrArg (P.ρ ⟨v,w,e⟩) ih

/-- For the correction terms of Section 12.4, `accumulate` transports
the first sum into the final module before adding the second. -/
theorem accumulate_comp (b : P.Values) (p : Path x y) (q : Path y z) :
    P.accumulate b (p.comp q) = P.carry q (P.accumulate b p) + P.accumulate b q := by
  induction q with
  | nil => exact (add_zero (P.accumulate b p)).symm
  | @cons v w q e ih =>
    change P.ρ ⟨v,w,e⟩ (P.accumulate b (p.comp q)) + b ⟨v,w,e⟩ = _
    rw [ih, map_add, add_assoc]
    rfl

variable (T : Type u) [CommRing T] [Algebra k T]

/-- The actual affine operations of Section 12.4 give a `word` on each
path, with concatenation realized by composition over the test algebra. -/
theorem word_comp (f : P.Family T) (p : Path x y) (q : Path y z) :
    P.word T f (p.comp q) = (P.word T f q).comp (P.word T f p) := by
  induction q with
  | nil => exact (AffineMap.id_comp (P.word T f p)).symm
  | @cons v w q e ih => exact congrArg (fun g => (f ⟨v,w,e⟩).val.comp g) ih

end SHIGURE.AffineReduction.Core
