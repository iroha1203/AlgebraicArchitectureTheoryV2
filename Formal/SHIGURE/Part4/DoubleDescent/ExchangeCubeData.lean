import Formal.SHIGURE.Part4.DoubleDescent.InterchangeGrid

/-! # The three-direction coherence in Theorem 10.6

## Implementation notes

Compare two ways to exchange the order of three restrictions at
each vertex of a mixed square. The input concerns the restriction
functors alone. It refers neither to a descent object nor to any
of its transition arrows. We use the homs of the specified natural
isomorphisms so that the equations can be composed with arbitrary
local structure maps.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type a} [Category.{b} E] {H : Type c} [Category.{d} H]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {E' : Type a'} [Category.{b'} E'] {H' : Type c'} [Category.{d'} H']
  {F : C ⥤ C'} {G : D ⥤ D'} {J : E ⥤ E'} {R : H ⥤ H'}
  (K : Grid C D E H) (N : Grid C' D' E' H')

/-- Restrict a pair of directions along a third one. Each vertex
has the two reduced words exchanging all three restrictions. -/
structure Cube (F : C ⥤ C') (G : D ⥤ D') (J : E ⥤ E') (R : H ⥤ H') where
  /-- The third direction crosses the two horizontal projections. -/
  top : Change K.p K.q N.p N.q F G
  /-- It crosses the two vertical projections. -/
  side : Change K.r K.s N.r N.s F J
  /-- The horizontal comparison on vertical overlaps. -/
  bottom : Change K.p' K.q' N.p' N.q' J R
  /-- The vertical comparison on horizontal overlaps. -/
  back : Change K.r' K.s' N.r' N.s' G R
  /-- Agreement at the projections p and r. -/
  left_src : ∀ X, N.p'.map (side.src.hom.app X) ≫ bottom.src.hom.app (K.r.obj X) ≫
    R.map (K.left.src.hom.app X) =
    N.left.src.hom.app (F.obj X) ≫ N.r'.map (top.src.hom.app X) ≫ back.src.hom.app (K.p.obj X)
  /-- Agreement at the projections q and r. -/
  left_tgt : ∀ X, N.q'.map (side.src.hom.app X) ≫ bottom.tgt.hom.app (K.r.obj X) ≫
    R.map (K.left.tgt.hom.app X) =
    N.left.tgt.hom.app (F.obj X) ≫ N.r'.map (top.tgt.hom.app X) ≫ back.src.hom.app (K.q.obj X)
  /-- Agreement at the projections p and s. -/
  right_src : ∀ X, N.p'.map (side.tgt.hom.app X) ≫ bottom.src.hom.app (K.s.obj X) ≫
    R.map (K.right.src.hom.app X) =
    N.right.src.hom.app (F.obj X) ≫ N.s'.map (top.src.hom.app X) ≫ back.tgt.hom.app (K.p.obj X)
  /-- Agreement at the projections q and s. -/
  right_tgt : ∀ X, N.q'.map (side.tgt.hom.app X) ≫ bottom.tgt.hom.app (K.s.obj X) ≫
    R.map (K.right.tgt.hom.app X) =
    N.right.tgt.hom.app (F.obj X) ≫ N.s'.map (top.tgt.hom.app X) ≫ back.tgt.hom.app (K.q.obj X)

end SHIGURE.Transition
