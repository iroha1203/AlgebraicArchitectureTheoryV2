import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeEdge
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubePaste

/-! # Detecting a remaining mixed square by a third direction

## Implementation notes

The two horizontal edges of the square are compared using all four
vertex identities. The vertical arrow can then be tested on the
common restriction. Only faithfulness is needed at this last step.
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
  {K : Grid C D E H} {N : Grid C' D' E' H'}

/-- Equation (10.1) holds exactly when it holds on the third cover. -/
theorem Cube.mixed_iff (W : Cube K N F G J R) [R.Faithful] {X : C}
    (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X) :
    K.Mixed θ η ↔ N.Mixed (X := F.obj X)
      (W.top.move ⟨X, θ⟩).iso (W.side.move ⟨X, η⟩).iso :=
  W.bottom.paste_iff (K.left.move ⟨X, θ⟩) (K.right.move ⟨X, θ⟩)
    (N.left.move (W.top.move ⟨X, θ⟩)) (N.right.move (W.top.move ⟨X, θ⟩))
    (W.side.src.app X) (W.side.tgt.app X)
    (Cube.edge W.top W.bottom K.left N.left W.side.src W.back.src
      ⟨X, θ⟩ (W.left_src X) (W.left_tgt X))
    (Cube.edge W.top W.bottom K.right N.right W.side.tgt W.back.tgt
      ⟨X, θ⟩ (W.right_src X) (W.right_tgt X))
    η.hom

end SHIGURE.Transition
