import Formal.SHIGURE.Part4.Ariadne.ExportedRead

/-! # Replacement of a generated family in every exterior in Theorem 11.9 -/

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

/-- Theorem 11.9. Apply the strict comparison to the generated
families with all candidates initially available. Permissions on
either side of the pullback can now be imposed independently. -/
def replace {U : Type e} {N : Type f} (a : U → Edge V) (b : N → V)
    {J₀ : Type h} [Groupoid.{z} J₀] {E' : Type*} {A : E' → Type*} [∀ d, Zero (A d)]
    (γ : J₀ ⥤ Expose.Reading (∀ u, R.A (a u).2.1) (∀ n, Vertical p (X (b n))))
    (v : ∀ d, J₀ → A d) (S : Set L.Candidate) (P : Set E') :
    StrictPair.Pair (Unify.recover F pF cF Set.univ ⋙ Expose.read a b H L Set.univ) γ
        (StrictPair.allowed (value F pF cF Set.univ) S) (StrictPair.allowed v P) ≌
      StrictPair.Pair (Unify.recover G pG cG (scope D Set.univ) ⋙
        Expose.renamed a b C M (scope D Set.univ)) γ
        (StrictPair.allowed (imageValue G pG cG D Set.univ) S) (StrictPair.allowed v P) :=
  Expose.external _ _ (transfer_restore F pF cF G pG cG D Set.univ)
    (restore_transfer F pF cF G pG cG D Set.univ)
    (shared F pF cF G pG cG D Set.univ a b)
    _ _ (candidate F pF cF G pG cG D Set.univ) γ v S P

end SHIGURE.Ariadne.Exported
