import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-! # Conjugating the face defect in Theorem 11.9

The two faces can belong to different presentations. Only the squares
for their two reference paths and the specified comparison are needed
to carry equation (11.2) from one face to the other.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} (R : Selection p q X) (T : Selection p q Y)
  {K : Cells.{u,v,s,r} V} {K' : Cells.{u',v',s',r'} W}
  (H : Frame K R) (H' : Frame K' T)

/-- Theorem 11.9. The object isomorphisms intertwining the reference
paths and the specified comparison carry the defect to the unique
coordinate solving (11.2) at the corresponding face. -/
theorem defect (f : K.F) (g : K'.F)
    (e : X (K.src f) ≅ Y (K'.src g)) (d : X (K.tgt f) ≅ Y (K'.tgt g))
    (hleft : R.path (K.left f) ≫ d.hom = e.hom ≫ T.path (K'.left g))
    (hright : R.path (K.right f) ≫ d.hom = e.hom ≫ T.path (K'.right g))
    (hcompare : arrow (H.compare f) ≫ d.hom = d.hom ≫ arrow (H'.compare g)) :
    kernel R T d (H.delta f) = H'.delta g := by
  apply H'.delta_unique
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← hleft, Category.assoc, ← hcompare, ← Category.assoc,
    H.delta_spec, Category.assoc, ← act R T d (H.delta f), ← Category.assoc,
    hright, Category.assoc]

end SHIGURE.Ariadne.Conjugate
