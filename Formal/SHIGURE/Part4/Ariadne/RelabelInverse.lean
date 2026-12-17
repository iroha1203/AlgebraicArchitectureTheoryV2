import Formal.SHIGURE.Part4.Ariadne.RelabelArrows
import Formal.SHIGURE.Part4.Ariadne.UnifyInverse

/-! # Strict inverse on all repairs in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable (D : Marking C L M) (S : Set L.Candidate)

/-- Theorem 11.9. Full faithfulness is witnessed by transporting
the actual labels back through the inverse vertex isomorphisms. -/
def fullyFaithful : (forward D S).FullyFaithful where
  preimage {A B'} := (arrows D S A B').symm
  map_preimage {A B'} f := (arrows D S A B').apply_symm_apply f
  preimage_map {A B'} f := (arrows D S A B').symm_apply_apply f

/-- Apply the strict inversion from Theorem 11.7 to the two
bijections of the comparison in Theorem 11.9. -/
def backward : Repair H' M (scope D S) ⥤ Repair H L S :=
  Unify.inverse (forward D S) (objects D S).bijective (fullyFaithful D S)

/-- The composite on the original presentation is the identity functor. -/
theorem forward_backward : forward D S ⋙ backward D S = 𝟭 _ :=
  Unify.comp_inverse _ (objects D S).bijective (fullyFaithful D S)

/-- The composite on the renamed presentation is the identity functor. -/
theorem backward_forward : backward D S ⋙ forward D S = 𝟭 _ :=
  Unify.inverse_comp _ (objects D S).bijective (fullyFaithful D S)

/-- The correction at each candidate keeps its identified value. -/
theorem candidate (A : Repair H L S) (a : L.Candidate) :
    ((forward D S).obj A).coord (names D a).val =
      Conjugate.kernel R T (C.j a.val.2.1) (A.coord a.val) := by
  change (objects D S A).coord (C.names.edges a.val) = _
  rw [coordinate, corrections_apply]

end SHIGURE.Ariadne.Relabel
