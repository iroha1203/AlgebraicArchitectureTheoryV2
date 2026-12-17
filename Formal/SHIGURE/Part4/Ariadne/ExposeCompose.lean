import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence

/-! # Composition of comparisons over common shared data in Theorem 11.9 -/

namespace SHIGURE.Ariadne.Expose
open CategoryTheory

universe u v w t a b c d i j
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {I'' : Type a} [Groupoid.{b} I''] {B : Type c} [Groupoid.{d} B]

/-- Theorem 11.9, primitive comparisons. When each comparison has a strict
inverse, the inverse functors in reverse order cancel the composite on both
presentations, including all arrows. -/
theorem comp_inverse (F : I ⥤ I') (G : I' ⥤ I) (F' : I' ⥤ I'') (G' : I'' ⥤ I')
    (hFG : F ⋙ G = 𝟭 I) (hGF : G ⋙ F = 𝟭 I')
    (hF'G' : F' ⋙ G' = 𝟭 I') (hG'F' : G' ⋙ F' = 𝟭 I'') :
    (F ⋙ F') ⋙ (G' ⋙ G) = 𝟭 I ∧ (G' ⋙ G) ⋙ (F ⋙ F') = 𝟭 I'' := by
  constructor
  · change F ⋙ (F' ⋙ G') ⋙ G = 𝟭 I
    rw [hF'G', Functor.id_comp, hFG]
  · change G' ⋙ (G ⋙ F) ⋙ F' = 𝟭 I''
    rw [hGF, Functor.id_comp, hG'F']

/-- Theorem 11.9, shared projection for `StrictPair.equivalence`. The two
comparisons use the same intermediate projection, so the outer projections
agree strictly after composition. -/
theorem comp_projection {β : I ⥤ B} {β' : I' ⥤ B} {β'' : I'' ⥤ B}
    (F : I ⥤ I') (F' : I' ⥤ I'') (hF : F ⋙ β' = β) (hF' : F' ⋙ β'' = β') :
    (F ⋙ F') ⋙ β'' = β := by
  change F ⋙ (F' ⋙ β'') = β
  rw [hF', hF]

/-- Theorem 11.9, candidate values for `StrictPair.restrict`. Reading both
comparisons with common candidate names and value types gives preservation
before any permission set is chosen. -/
theorem comp_candidate {E : Type i} {A : E → Type j}
    (F : I ⥤ I') (F' : I' ⥤ I'')
    (z : ∀ d, I → A d) (z' : ∀ d, I' → A d) (z'' : ∀ d, I'' → A d)
    (hz : ∀ d x, z' d (F.obj x) = z d x) (hz' : ∀ d x, z'' d (F'.obj x) = z' d x) :
    ∀ d x, z'' d ((F ⋙ F').obj x) = z d x :=
  fun d x => (hz' d (F.obj x)).trans (hz d x)

end SHIGURE.Ariadne.Expose
