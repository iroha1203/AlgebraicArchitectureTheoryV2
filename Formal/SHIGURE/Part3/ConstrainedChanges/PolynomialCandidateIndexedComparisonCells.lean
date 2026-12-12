import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverStructureMap

/-! # Comparing diagrams over a prescribed base

## Implementation notes

Use the underlying coefficient isomorphisms on the entire diagram
core. Keep the identity at the original translation index.
-/

universe b h i hi j hj v u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory Opposite

variable {B : Type b} [Category.{h} B] {X : B}
    (G : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v,u})
    (I : Type i) [Category.{hi} I] (J : Type j) [Category.{hj} J]
    {T U V : Over X} (a : I) (F : J ⥤ G.obj ⟨op T.left⟩)
local notation "rows" => diagramGroupoidFamily G J
local notation "ambient" => withConstantIndex I rows
local notation "target" => Pseudofunctor.comp (Functor.toPseudoFunctor (Functor.op (Over.forget X))) ambient

/-- For Theorem 8.6 the unit on the indexed comparison family
is the original unit at every vertex. -/
theorem indexedUnit :
    ((target).mapId ⟨op T⟩).hom.toNatTrans.app (a, Core.mk F) =
      (𝟙 a, CoreHom.mk (Functor.isoWhiskerLeft F (Cat.Hom.toNatIso (G.mapId ⟨op T.left⟩)))) := by
  rw [overUnit ambient T]
  apply Prod.ext
  · rfl
  · apply Core.hom_ext
    apply NatTrans.ext
    funext v
    exact diagramGroupoidFamily_unit_component G J (op T.left) (Core.mk F) v

/-- For Theorem 8.6 the two-step comparison on the indexed family
uses the original compositor on every path of Definition 8.5. -/
theorem indexedPair (f : U ⟶ T) (g : V ⟶ U) :
    ((target).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (a, Core.mk F) =
      (𝟙 a, CoreHom.mk (Functor.isoWhiskerLeft F
        (Cat.Hom.toNatIso (G.mapComp f.left.op.toLoc g.left.op.toLoc)))) := by
  rw [overPair ambient f g]
  apply Prod.ext
  · rfl
  · apply Core.hom_ext
    apply NatTrans.ext
    funext v
    exact diagramGroupoidFamily_comp_component G J f.left.op g.left.op (Core.mk F) v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
