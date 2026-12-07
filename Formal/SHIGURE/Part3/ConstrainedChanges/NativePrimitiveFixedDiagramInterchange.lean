import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionPresentation
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Read the original coefficient and theory interchange on fixed primitive completions -/

universe b hb i hi j hj k hk u hu r
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges

variable {B : Type b} [Category.{hb} B] {I : Type i} [Category.{hi} I]
  (family : CoefficientTheoryFamily.{b,i,hb,hi,hu,u} B I)
  {R S : B} (f : R ⟶ S) {T T' : I} (theoryMap : T ⟶ T')
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ family.fiber R T')
  (Raw : family.fiber R T' → family.fiber R T' → Type r)
  (hom : ∀ x y, Raw x y ≃ (x ⟶ y))

/-- The two fixed-theory transport routes compare by Setting 7.1's actual χ
on every primitive completion, including the transported fixed identification. -/
def nativePrimitiveFixedDiagramInterchange :=
  Functor.isoWhiskerLeft (nativePrimitiveFixedCompletionEquivalence Raw hom ι fixed).functor
    (diagramCompletionPostcomposeIso ι fixed (family.interchange f theoryMap))

/-- The comparison at each original primitive vertex is the actual semantic χ. -/
theorem nativePrimitiveFixedDiagramInterchange_vertex
    (D : NativePrimitiveFixedCompletion Raw hom ι fixed) (v : J) :
    ((nativePrimitiveFixedDiagramInterchange family f theoryMap ι fixed Raw hom).hom.app D).fst.iso.hom.app v =
      (family.interchange f theoryMap).hom.app (D.val.vertex v) :=
  rfl

/-- The original χ commutes with the full independently given primitive H,
including ordinary noninvertible arrows in the source diagram. -/
theorem nativePrimitiveFixedDiagramInterchange_edge
    (D : NativePrimitiveFixedCompletion Raw hom ι fixed) {v w : J} (edge : v ⟶ w) :
    (family.theoryPullback R theoryMap ⋙ family.coefficientChange f T).map
          (hom _ _ (D.val.edge edge)) ≫ (family.interchange f theoryMap).hom.app (D.val.vertex w) =
      (family.interchange f theoryMap).hom.app (D.val.vertex v) ≫
        (family.coefficientChange f T' ⋙ family.theoryPullback S theoryMap).map
          (hom _ _ (D.val.edge edge)) :=
  family.interchange_naturality f theoryMap (hom _ _ (D.val.edge edge))

end SHIGURE.ConstrainedChanges
end
