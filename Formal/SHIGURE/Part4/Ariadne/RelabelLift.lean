import Formal.SHIGURE.Part4.Ariadne.RelabelObjects
import Formal.SHIGURE.Part4.Ariadne.ConjugateProjection

/-! # Recovering the lifts and core reselections in Theorem 11.9

Strong opcartesianness of the original edges determines the transported
lifts from the squares on operations, both before and after repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}

/-- Cancel the original square of a presentation comparison using
`Repair.lift_iff`. Only the target isomorphism acts on the lift. -/
theorem lift_of_square (C : Comparison H H') (a : Edge V)
    (b : Vertical (p ⋙ q) (X a.2.1))
    (c : Vertical (p ⋙ q) (Y (C.names.edges a).2.1))
    (h : (R.original a ≫ arrow b) ≫ (C.j a.2.1).hom =
      (C.j a.1).hom ≫ T.original (C.names.edges a) ≫ arrow c) :
    c = Conjugate.vertical (p ⋙ q) (C.j a.2.1) b := by
  apply (Repair.lift_iff T (C.names.edges a) _ _).mp
  apply (cancel_epi (C.j a.1).hom).mp
  rw [← h, Category.assoc, ← Conjugate.square (C.j a.2.1) b,
    ← Category.assoc, C.valid.original a, Category.assoc]

/-- Theorem 11.9. The square for the reference operations determines
the conjugate reference lift before any permission set is chosen. -/
theorem reference_lift (C : Comparison H H') (a : Edge V) :
    T.lift (C.names.edges a) = Conjugate.vertical (p ⋙ q) (C.j a.2.1) (R.lift a) :=
  lift_of_square C a (R.lift a) (T.lift (C.names.edges a)) (C.valid.base a)

/-- Theorem 11.9. Projecting the reference lift transports the core
reselection along the image of the same target isomorphism. -/
theorem core (C : Comparison H H') (a : Edge V) :
    T.core (C.names.edges a) = Conjugate.vertical q (p.mapIso (C.j a.2.1)) (R.core a) := by
  rw [← T.over, ← R.over, reference_lift C a]
  exact Conjugate.project p q (C.j a.2.1) (R.lift a)

/-- Theorem 11.9. For every scope of the matched candidate names,
the operation square for `objects` determines each actual repair lift. -/
theorem lift (D : Marking C L M) (S : Set L.Candidate) (A : Repair H L S) (a : Edge V) :
    (objects D S A).lift (C.names.edges a) =
      Conjugate.vertical (p ⋙ q) (C.j a.2.1) (A.lift a) := by
  apply lift_of_square C a (A.lift a) ((objects D S A).lift (C.names.edges a))
  rw [← A.factor a, ← (objects D S A).factor (C.names.edges a)]
  exact op D S A a

end SHIGURE.Ariadne.Relabel
