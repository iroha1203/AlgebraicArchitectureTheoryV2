import Formal.SHIGURE.Part4.Ariadne.ReplacementExistData

/-! # Sufficiency for arbitrary exteriors in Corollary 11.25 -/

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
  {T : Type a} (f : LocalRepair H L.P (U.inter W) → T)
  (g : LocalRepair H' L'.P (U'.inter W') → T)

include c c' in
/-- The two covers may use different internal names and permission sets.
Only the resulting relations on the shared values are compared. -/
theorem existence (hf : Function.Injective f) (hg : Function.Injective g)
    (e : Set.range (inside L H S U W f) = Set.range (inside L' H' S' U' W' g))
    (v : Set.range (exterior L H S U W f) = Set.range (exterior L' H' S' U' W' g)) :
    Nonempty (Repair H L S) ↔ Nonempty (Repair H' L' S') := by
  rw [exists_iff L H S U W c f hf, exists_iff L' H' S' U' W' c' g hg, e, v]

end SHIGURE.Ariadne.Replacement
