import Formal.SHIGURE.Part4.Ariadne.StrictPairMap

/-! # The unit for strict composition in Theorem 11.9

## Implementation notes

The two projection equalities identify the endpoints of the shared
unit. Transport along their composite expresses the identity in the
shared groupoid even when the endpoints differ definitionally.
-/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {P : Set I} {P' : Set I'}
  (F : I ⥤ I') (G : I' ⥤ I) (hF : F ⋙ β' = β) (hG : G ⋙ β = β')
  (pF : ∀ x ∈ P, F.obj x ∈ P') (pG : ∀ x ∈ P', G.obj x ∈ P)
  (η : 𝟭 I ≅ F ⋙ G)
  (hη : ∀ x, β.map (η.hom.app x) =
    eqToHom (((Functor.congr_obj hG (F.obj x)).trans (Functor.congr_obj hF x)).symm))
  (γ : J ⥤ B) (Q : Set J)

/-- The shared identity hypothesis of Theorem 11.9 makes the internal
unit compatible with the identity of the external object. -/
def unitAt (x : Pair β γ P Q) :
    x ≅ (map G hG pG γ Q).obj ((map F hF pF γ Q).obj x) :=
  asIso (arrow (x := x) (y := (map G hG pG γ Q).obj ((map F hF pF γ Q).obj x))
    (η.hom.app x.left) (𝟙 x.right) (by
      rw [hη x.left, γ.map_id, Category.comp_id, eqToHom_trans]))

/-- Theorem 11.9. The unit on the chosen full subcategories is natural
on strict pairs by internal naturality and the external identity laws. -/
def unit : 𝟭 _ ≅ map F hF pF γ Q ⋙ map G hG pG γ Q :=
  NatIso.ofComponents (unitAt F G hF hG pF pG η hη γ Q) fun {x y} f => by
    apply ext
    · exact η.hom.naturality (left f)
    · exact (Category.comp_id (right (x := x) (y := y) f)).trans (Category.id_comp _).symm

end SHIGURE.Ariadne.StrictPair
