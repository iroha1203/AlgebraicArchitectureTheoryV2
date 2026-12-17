import Formal.SHIGURE.Part4.Ariadne.StrictPairUnit
import Formal.SHIGURE.Part4.Ariadne.StrictPairCounit

/-! # Replacement for every scope in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {γ : J ⥤ B}
  {P : Set I} {P' : Set I'} {Q : Set J}

/-- Theorem 11.9. Preservation of candidate values restricts a
functor to each permitted full subgroupoid. -/
theorem restrict {E : Type i} {A : E → Type j} [∀ d, Zero (A d)]
    (F : I ⥤ I') (z : ∀ d, I → A d) (z' : ∀ d, I' → A d)
    (hz : ∀ d x, z' d (F.obj x) = z d x) (S : Set E) :
    ∀ x ∈ allowed z S, F.obj x ∈ allowed z' S := by
  intro x hx d hd
  exact (hz d x).trans (hx d hd)

/-- Theorem 11.9. For arbitrary external data and independent
scopes, the strict pullbacks are equivalent. The two supplied
natural isomorphisms need only exhibit quasi-inverses. The
triangle identity is arranged by mathlib's equivalence constructor. -/
def equivalence {E : Type i} {A : E → Type j} [∀ d, Zero (A d)]
    {D : Type l} {V : D → Type m} [∀ d, Zero (V d)]
    (F : I ⥤ I') (G : I' ⥤ I) (hF : F ⋙ β' = β) (hG : G ⋙ β = β')
    (η : 𝟭 I ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 I')
    (hη : ∀ x, β.map (η.hom.app x) =
      eqToHom ((Functor.congr_obj hG (F.obj x)).trans (Functor.congr_obj hF x)).symm)
    (hε : ∀ x, β'.map (ε.hom.app x) =
      eqToHom ((Functor.congr_obj hF (G.obj x)).trans (Functor.congr_obj hG x)))
    (z : ∀ d, I → A d) (z' : ∀ d, I' → A d)
    (fz : ∀ d x, z' d (F.obj x) = z d x) (gz : ∀ d x, z d (G.obj x) = z' d x)
    (γ : J ⥤ B) (v : ∀ d, J → V d) (S : Set E) (T : Set D) :
    Pair β γ (allowed z S) (allowed v T) ≌ Pair β' γ (allowed z' S) (allowed v T) :=
  let pF := restrict F z z' fz S
  let pG := restrict G z' z gz S
  CategoryTheory.Equivalence.mk
    (map F hF pF γ _) (map G hG pG γ _)
    (unit F G hF hG pF pG η hη γ _) (counit F G hF hG pF pG ε hε γ _)

end SHIGURE.Ariadne.StrictPair
