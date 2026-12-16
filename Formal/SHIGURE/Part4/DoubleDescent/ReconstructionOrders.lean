import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionFaces
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural

/-! # The two orders of reconstruction and their unique comparison

## Implementation notes

The standard restriction comparisons concern the original chart
families of global objects. The two squares for their components are
inputs. They yield a change of presentation before any global object
is recovered. Thus neither the comparison of the two preimages nor a
commutation law for the two inverse functors is assumed.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]
universe a b i j l m
namespace Grid
variable {K : Grid C D E H}
  {P : ObjectProperty (Data K.p K.q)} {Q : ObjectProperty (Data K.r K.s)}
  {A : Type a} [Category.{b} A] {I : Type i} [Category.{j} I] {J : Type l} [Category.{m} J]

universe i' j' l' m'
variable {I' : Type i'} [Category.{j'} I'] {J' : Type l'} [Category.{m'} J']
  (S : K.Stage P Q A I J) (T : K.transpose.Stage Q P A I' J')

/-- Restrict in the opposite order, then restore the order of the axes. -/
def other : A ⥤ K.Checked P Q :=
  T.restrict ⋙ K.transpose.switchAxes Q P

/-- Perform the opposite reconstruction and put its local identification
back in the first order. -/
def reversed (X : K.Checked P Q) : Reconstruction.Lift (other T) X :=
  let Y := T.recover ((K.switchAxes P Q).obj X)
  ⟨Y.obj, (K.transpose.switchAxes Q P).mapIso Y.localIso⟩

/-- Standard comparisons at the local charts, compatible on each kind of overlap. -/
structure Faces where
  /-- The natural isomorphism exchanging the two restrictions on all charts. -/
  iso : S.restrict ⋙ K.localFamily P Q ≅ other T ⋙ K.localFamily P Q
  /-- Compatibility with the horizontal transition. -/
  horizontal : ∀ X, K.p.map (iso.hom.app X) ≫ ((other T).obj X).obj.θ.hom =
    (S.restrict.obj X).obj.θ.hom ≫ K.q.map (iso.hom.app X)
  /-- Compatibility with the vertical transition. -/
  vertical : ∀ X, K.r.map (iso.hom.app X) ≫ ((other T).obj X).obj.η.hom =
    (S.restrict.obj X).obj.η.hom ≫ K.s.map (iso.hom.app X)

namespace Faces
variable {S T} (e : Faces S T)

/-- The second order with identifications expressed in the first presentation. -/
def recover (X : K.Checked P Q) : Reconstruction.Lift S.restrict X :=
  Reconstruction.change (align _ _ e.iso e.horizontal e.vertical) (reversed T X)

/-- Only the standard chart comparison precedes the second local identification. -/
theorem recover_app (X : K.Checked P Q) :
    (e.recover X).localIso.hom.hom.app =
      e.iso.hom.app (reversed T X).obj ≫ (reversed T X).localIso.hom.hom.app := rfl

attribute [local instance] Stage.restrict_isEquivalence

/-- The natural isomorphism of both reconstruction functors on the double category. -/
def xi : Reconstruction.functor S.recover ≅ Reconstruction.functor e.recover :=
  Reconstruction.comparison S.recover e.recover

/-- The comparison is unique already when tested on chart families. -/
theorem unique (X : K.Checked P Q) :
    ∃! g : (S.recover X).obj ≅ (e.recover X).obj,
      (S.restrict.map g.hom).hom.app ≫ (e.recover X).localIso.hom.hom.app =
        (S.recover X).localIso.hom.hom.app := by
  refine ⟨e.xi.app X, congrArg (fun f => (K.localFamily P Q).map f)
    ((S.recover X).xi_comm (e.recover X)), ?_⟩
  intro g h
  exact Iso.ext ((S.recover X).xi_unique (e.recover X) g.hom
    ((K.localFamily P Q).map_injective h))

/-- Compatibility with any fixed trivialization satisfying both transition equations. -/
theorem fixed {X : K.Checked P Q} {B : A} (α : X ≅ S.restrict.obj B) :
    e.xi.hom.app X ≫ ((e.recover X).trivialization α).hom =
      ((S.recover X).trivialization α).hom :=
  Reconstruction.comparison_fixed S.recover e.recover α

end Faces
end Grid
end SHIGURE.Transition
