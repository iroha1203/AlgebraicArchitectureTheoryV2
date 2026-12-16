import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural

/-! # The endpoint square of Theorem 10.8

## Implementation notes

Use Construction 8.8 itself. The change of endpoints in this square is
allowed to commute up to a specified isomorphism. In particular, the local
fixed endpoint need not be definitionally equal to the restriction.
There is no need for essential surjectivity on endpoints since the
global endpoint is already fixed.
-/

noncomputable section
namespace SHIGURE.MarkedDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {F : C ⥤ M} {G : D ⥤ N} {R : C ⥤ D} {S : M ⥤ N}
  (e : R ⋙ G ≅ F ⋙ S) {a : M} {b : N} (δ : S.obj a ≅ b)

/-- Restrict actual records including their endpoint identification. -/
abbrev restrict : EndpointFiber F a ⥤ EndpointFiber G b :=
  endpointFiberMap R S e a b δ

/-- The local mark includes both boundary comparisons in their given order. -/
theorem local_mark (X : EndpointFiber F a) :
    ((restrict e δ).obj X).iso.hom = e.hom.app X.fst ≫ S.map X.iso.hom ≫ δ.hom := rfl

/-- Transport a local marking to the restriction of a chosen global record. -/
def onRestriction (X : EndpointFiber G b) (L : Lift R X.fst) :
    S.obj (F.obj L.obj) ≅ S.obj a :=
  (e.app L.obj).symm ≪≫ G.mapIso L.localIso ≪≫ X.iso ≪≫ δ.symm

/-- The transported mark on arrows includes the inverse comparisons on both ends. -/
theorem onRestriction_hom (X : EndpointFiber G b) (L : Lift R X.fst) :
    (onRestriction e δ X L).hom =
      e.inv.app L.obj ≫ G.map L.localIso.hom ≫ X.iso.hom ≫ δ.inv := rfl

/-- Recover the marking and its inverse on the chosen record. -/
def mark [S.Full] [S.Faithful] (X : EndpointFiber G b) (L : Lift R X.fst) :
    F.obj L.obj ≅ a :=
  S.preimageIso (onRestriction e δ X L)

/-- Restricting the recovered marking recovers the full local composite. -/
theorem mark_formula [S.Full] [S.Faithful] (X : EndpointFiber G b) (L : Lift R X.fst) :
    S.map (mark e δ X L).hom = (onRestriction e δ X L).hom :=
  S.map_preimage _

end SHIGURE.MarkedDescent
