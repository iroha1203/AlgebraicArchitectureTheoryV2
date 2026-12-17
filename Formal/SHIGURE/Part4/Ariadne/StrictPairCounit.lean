import Formal.SHIGURE.Part4.Ariadne.StrictPairMap

/-! # The counit on the strict pullback in Theorem 11.9

## Implementation notes

The internal counit pairs with the external identity because its
shared image is the transport determined by the two projection
equalities. The pullback is a groupoid, so `asIso` supplies the
inverse without a separate hypothesis on the inverse counit.
-/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {P : Set I} {P' : Set I'}

/-- Theorem 11.9. The shared identity condition on the counit gives
the strict square for each allowed pair. The permission hypotheses
come from preservation of candidate values in both directions. -/
def counit (F : I ⥤ I') (G : I' ⥤ I) (hF : F ⋙ β' = β) (hG : G ⋙ β = β')
    (pF : ∀ x ∈ P, F.obj x ∈ P') (pG : ∀ x ∈ P', G.obj x ∈ P)
    (ε : G ⋙ F ≅ 𝟭 I')
    (hε : ∀ x, β'.map (ε.hom.app x) =
      eqToHom ((Functor.congr_obj hF (G.obj x)).trans (Functor.congr_obj hG x)))
    (γ : J ⥤ B) (Q : Set J) :
    map G hG pG γ Q ⋙ map F hF pF γ Q ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x =>
    asIso (arrow (x := changeLeft F hF pF γ Q (changeLeft G hG pG γ Q x)) (y := x)
      (ε.hom.app x.left) (𝟙 x.right) (by
        rw [hε x.left]
        exact (eqToHom_trans _ _).trans ((congrArg (fun g =>
          eqToHom (changeLeft F hF pF γ Q (changeLeft G hG pG γ Q x)).same ≫ g)
          (γ.map_id x.right)).trans (Category.comp_id _)).symm))) (by
    intro x y f
    apply ext
    · exact ε.hom.naturality (left f)
    · exact (Category.comp_id (right (x := x) (y := y) f)).trans
        (Category.id_comp (right (x := x) (y := y) f)).symm)

end SHIGURE.Ariadne.StrictPair
