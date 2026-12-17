import Formal.SHIGURE.Part4.Ariadne.ReplaceUnit
import Formal.SHIGURE.Part4.Ariadne.ReplaceCounit

/-! # Unrestricted replacement for every exterior in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- Theorem 11.9. A natural comparison over the shared groupoid
suffices for unrestricted gluing with any exterior. The unit and
counit use identities on the exterior, so the triangle equation
reduces to the original internal one. -/
def equivalence (α : F.functor ⋙ β' ≅ β) :
    CategoricalPullback β γ ≌ CategoricalPullback β' γ where
  functor := forward F γ α
  inverse := backward F α γ
  unitIso := unit F γ α
  counitIso := counit F γ α
  functor_unitIso_comp x := by
    apply CategoricalPullback.hom_ext
    · exact F.functor_unitIso_comp x.fst
    · exact Category.id_comp _

/-- The internal part of an arrow is precisely its image under F. -/
theorem internal_map {x y : CategoricalPullback β γ} (f : x ⟶ y) :
    ((equivalence F γ α).functor.map f).fst = F.functor.map f.fst := rfl

/-- The original external arrow survives replacement without a cast. -/
theorem external_map {x y : CategoricalPullback β γ} (f : x ⟶ y) :
    ((equivalence F γ α).functor.map f).snd = f.snd := rfl

end SHIGURE.Ariadne.Replace
