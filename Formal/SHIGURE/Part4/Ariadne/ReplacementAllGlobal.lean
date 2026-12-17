import Formal.SHIGURE.Part4.Ariadne.ReplacementPairIso
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllRecode
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllOver

/-! # Replacement between two actual closed covers in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)
  (c : Closed.Covers (Mayer.pieces U W))
universe u' v' w' t' i' j' m' n' s' r' a b
variable {V' : Type u'} [Quiver.{v'} V'] {E' : Type w'} [Category.{t'} E']
  {B' : Type i'} [Category.{j'} B'] {D' : Type m'} [Category.{n'} D']
  {p' : E' ⥤ B'} {q' : B' ⥤ D'} {X' : V' → E'} {K' : Cells.{u',v',s',r'} V'}
  (L' : Layout K') {R' : Selection p' q' X'} (H' : Frame K' R') (S' : Set L'.Candidate)
  (U' W' : Closed K') (c' : Closed.Covers (Mayer.pieces U' W'))
  {T : Type a} [Groupoid.{b} T]
  (M : LocalRepair H L.P (U.inter W) ⥤ T) [M.Faithful] (iM : Function.Injective M.obj)
  (N : LocalRepair H' L'.P (U'.inter W') ⥤ T) [N.Faithful] (iN : Function.Injective N.obj)

/-- Identify each overlap in a common groupoid of declarations.
The two pieces need only supply the comparison data of Theorem 11.9.
In particular the exterior can be identified strictly even if its
two types depend on different ambient presentations. -/
def globalEquivalence
    (e : Over (Patch.restrict H L.P (U.inter_left W) ⋙ M)
      (Patch.restrict H' L'.P (U'.inter_left W') ⋙ N)
      (StrictPair.allowed (values L H U) S) (StrictPair.allowed (values L' H' U') S'))
    (f : Over (Patch.restrict H L.P (U.inter_right W) ⋙ M)
      (Patch.restrict H' L'.P (U'.inter_right W') ⋙ N)
      (StrictPair.allowed (values L H W) S) (StrictPair.allowed (values L' H' W') S')) :
    Repair H L S ≌ Repair H' L' S' :=
  let a := (Cat.equivOfIso (gluing L H S U W c)).trans (recode _ _ _ _ M iM)
  let b := (Cat.equivOfIso (gluing L' H' S' U' W' c')).trans (recode _ _ _ _ N iN)
  a.trans ((overBoth _ _ _ _ e f).trans b.symm)

end SHIGURE.Ariadne.Replacement
