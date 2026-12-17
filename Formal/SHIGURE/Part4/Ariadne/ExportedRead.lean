import Formal.SHIGURE.Part4.Ariadne.ExportedData

/-! # Shared and candidate readings after transfer in Theorem 11.9 -/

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

variable {U : Type e} {N : Type f} (a : U → Edge V) (b : N → V)

/-- The shared projection agrees on both objects and arrows after
recovery. Only the selected edges and vertices are read. -/
theorem shared :
    transfer F pF cF G pG D S ⋙ Unify.recover G pG cG (scope D S) ⋙
        Expose.renamed a b C M (scope D S) =
      Unify.recover F pF cF S ⋙ Expose.read a b H L S := by
  rw [← Functor.assoc, decode, Functor.assoc, Expose.shared]

/-- The original candidate values of a family are the readings
of the recovered repair, independent of its private coordinates. -/
def value (d : L.Candidate) (x : Glue F S) : R.A d.val.2.1 :=
  Expose.value H L S d ((Unify.recover F pF cF S).obj x)

/-- Read the corresponding candidate in the second presentation
with the same kernel coordinates. -/
def imageValue (d : L.Candidate) (y : Glue G (scope D S)) : R.A d.val.2.1 :=
  Expose.imageValue D S d ((Unify.recover G pG cG (scope D S)).obj y)

/-- Theorem 11.9. Every named candidate keeps its value. -/
theorem candidate (d : L.Candidate) (x : Glue F S) :
    imageValue G pG cG D S d ((transfer F pF cF G pG D S).obj x) =
      value F pF cF S d x := by
  have h := CategoryTheory.Functor.congr_obj (decode F pF cF G pG cG D S) x
  exact (congrArg (Expose.imageValue D S d) h).trans
    (Expose.forward_value D S d ((Unify.recover F pF cF S).obj x))

end SHIGURE.Ariadne.Exported
