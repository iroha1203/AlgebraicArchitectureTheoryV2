import Formal.SHIGURE.Part4.Ariadne.PinFrameDefect
import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript

/-! # Inherited comparisons and coherence in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V} {a b : Path x y}

/-- The context equalities in `Substitute.step` change only the path
indices. Even arbitrary edge tables give the same signed comparison. -/
theorem offset_reindex (T : Edge V → A → A) {p q : Path x y}
    (h : a = p) (h' : b = q) (e : Step K.toFaces p q) :
    offset T K c (Substitute.reindex h h' e) = offset T K c e := by
  cases h
  cases h'
  rfl

/-- In Proposition 11.10 the suffix of an inherited step carries
every comparison vector by the original linear part. -/
theorem carry_embed (p : Path x y) (z : A) :
    carry (table ∘ reference D R v) ((embed D).path p) z =
      carry (table ∘ R) p z := by
  rw [carry_table, word_reference, carry_table]

/-- Both orientations of an inherited step use the original face
label in `compareAt` and preserve the sign of its transport. -/
theorem offset_embed (e : Step K.toFaces a b) :
    offset (table ∘ reference D R v) (shape D) (compareAt D c)
      ((embed D).step K (extra D) e) = offset (table ∘ R) K c e := by
  cases e with
  | positive f _ p =>
    rw [Substitute.step_positive, offset_reindex]
    exact carry_embed D R v p (c f)
  | negative f _ p =>
    rw [Substitute.step_negative, offset_reindex]
    exact congrArg Neg.neg (carry_embed D R v p (c f))

/-- Replay of any original script is independent of the prescribed
translations on the new copies, even before checking coherence. -/
theorem replay_embed (l : Script K.toFaces a b) :
    replay (table ∘ reference D R v) (shape D) (compareAt D c)
      ((embed D).script K (extra D) l) = replay (table ∘ R) K c l := by
  induction l with
  | nil => rfl
  | cons l e ih => exact congrArg₂ (· + ·) (offset_embed D R c v e) ih

/-- Proposition 11.10. The actual pasted affine arrow on every
inherited script is unchanged under the original face alignment. -/
theorem arrow_paste_embed (l : Script K.toFaces a b) :
    arrow ((environment D L R c v align).paste ((embed D).script K (extra D) l)) =
      arrow ((frame L R K c align).paste l) := by
  rw [replay_table, replay_table, replay_embed]

/-- Proposition 11.10 adds no three-cells. Equality of the two actual
comparisons is therefore preserved and reflected on each old cell. -/
theorem coherent_iff :
    (environment D L R c v align).Coherent ↔ (frame L R K c align).Coherent := by
  have h (g : K.G) (l : Script K.toFaces (K.initial g) (K.final g)) :
      (environment D L R c v align).paste ((embed D).script K (extra D) l) =
        (frame L R K c align).paste l :=
    arrow_injective (arrow_paste_embed D L R c v align l)
  constructor
  · intro H g
    exact (h g (K.upper g)).symm.trans ((H g).trans (h g (K.lower g)))
  · intro H g
    exact (h g (K.upper g)).trans ((H g).trans (h g (K.lower g)).symm)

end SHIGURE.Ariadne.Pin
