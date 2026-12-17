import Formal.SHIGURE.Part4.Ariadne.ExposeExternal
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # The original comparison in generated local coordinates in Theorem 11.9

## Implementation notes

Use the families of charts of Theorem 11.7 on the two presentations.
The two covers, fields and choices of sections are independent. The
forward direction recovers actual operations from the first family
and encodes the resulting comparison in the second family.
-/

noncomputable section
namespace SHIGURE.Ariadne.Exported
open Rename Relabel Assembly
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z e f l' o'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {k' : Type o'} [Field k'] [∀ x, Module k' (T.A x)]
  {J : Type l} {J' : Type l'}
  (F : J → Chart k L H)
  (pF : ∀ i j, j ≠ i → (F j).U.edges ⊆ (F i).O)
  (cF : Closed.Covers (fun i => (F i).U))
  (G : J' → Chart k' M H')
  (pG : ∀ i j, j ≠ i → (G j).U.edges ⊆ (G i).O)
  (cG : Closed.Covers (fun i => (G i).U))
  (D : Marking C L M) (S : Set L.Candidate)

/-- Theorem 11.9. Recover, compare, and take the new coordinates. -/
def transfer (D : Marking C L M) (S : Set L.Candidate) :
    Glue F S ⥤ Glue G (scope D S) :=
  Unify.recover F pF cF S ⋙ forward D S ⋙ Unify.coordinates G pG (scope D S)

/-- The reverse operation with the two roles interchanged. -/
def restore (D : Marking C L M) (S : Set L.Candidate) :
    Glue G (scope D S) ⥤ Glue F S :=
  Unify.recover G pG cG (scope D S) ⋙ backward D S ⋙ Unify.coordinates F pF S

/-- Read back a generated family after transfer. This equality of
functors controls both repairs and all comparisons between them. -/
theorem decode :
    transfer F pF cF G pG D S ⋙ Unify.recover G pG cG (scope D S) =
      Unify.recover F pF cF S ⋙ forward D S := by
  rw [transfer, Functor.assoc, Functor.assoc, Unify.coordinates_recover, Functor.comp_id]

/-- Encoding the input and decoding the output yields precisely
the primitive comparison of actual repairs. -/
theorem actual :
    Unify.coordinates F pF S ⋙ transfer F pF cF G pG D S ⋙
      Unify.recover G pG cG (scope D S) = forward D S := by
  rw [decode, ← Functor.assoc, Unify.coordinates_recover, Functor.id_comp]

/-- Transfer and return cancel on every family and every arrow,
regardless of the section chosen in the intermediate representation. -/
theorem transfer_restore :
    transfer F pF cF G pG D S ⋙ restore F pF G pG cG D S = 𝟭 _ := by
  rw [restore, ← Functor.assoc, decode, Functor.assoc, ← Functor.assoc (forward D S),
    forward_backward, Functor.id_comp, Unify.recover_coordinates]

/-- Decoding after return extracts the inverse comparison. -/
theorem decode_restore :
    restore F pF G pG cG D S ⋙ Unify.recover F pF cF S =
      Unify.recover G pG cG (scope D S) ⋙ backward D S := by
  rw [restore, Functor.assoc, Functor.assoc, Unify.coordinates_recover, Functor.comp_id]

/-- The new coordinates are recovered completely by the reverse
composite, including the private kernel entries. -/
theorem restore_transfer :
    restore F pF G pG cG D S ⋙ transfer F pF cF G pG D S = 𝟭 _ := by
  rw [transfer, ← Functor.assoc, decode_restore, Functor.assoc, ← Functor.assoc (backward D S),
    backward_forward, Functor.id_comp, Unify.recover_coordinates]

end SHIGURE.Ariadne.Exported
