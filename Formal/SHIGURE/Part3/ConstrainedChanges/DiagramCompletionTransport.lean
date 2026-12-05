import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Meaning-functor transport of all diagram completions

## Implementation notes

Transport uses the existing endpoint-fiber map. Associativity of actual
functor composition supplies its square; the original fixed isomorphism
is transported, including its component at every fixed vertex.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Functor
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]

/-- Postcomposition and fixed-shape restriction commute by the actual functor associator. -/
def diagramPostcomposeRestrictionIso (ι : K ⥤ J) (F : A ⥤ B) :
    ((whiskeringRight J A B).obj F).core ⋙ diagramRestriction ι ≅
      diagramRestriction ι ⋙ ((whiskeringRight K A B).obj F).core :=
  NatIso.ofComponents (fun D => Core.isoMk (Functor.associator ι D.of F).symm)
    (by
      intro D E β
      apply Core.hom_ext
      ext k
      change F.map (β.iso.hom.app (ι.obj k)) ≫ 𝟙 _ =
        𝟙 _ ≫ F.map (β.iso.hom.app (ι.obj k))
      simp)

/-- Every meaning functor transports all ordinary edges and all completion comparisons. -/
def diagramCompletionPostcompose (ι : K ⥤ J) (fixed : K ⥤ A) (F : A ⥤ B) :
    DiagramCompletion ι fixed ⥤ DiagramCompletion ι (fixed ⋙ F) :=
  endpointFiberMap (((whiskeringRight J A B).obj F).core)
    (((whiskeringRight K A B).obj F).core) (diagramPostcomposeRestrictionIso ι F)
    (Core.mk fixed) (Core.mk (fixed ⋙ F)) (Iso.refl _)

end SHIGURE.ConstrainedChanges
