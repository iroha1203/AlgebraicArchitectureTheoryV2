import Formal.SHIGURE.Part4.DoubleDescent.GridCopyRestriction

/-! # Finite splittings at the intermediate steps of Theorem 10.6

## Implementation notes

For coefficient-first descent it suffices to bind the covers of the cells
on each piece. In the other order the whole native structure has to split
on one common refinement at each open. This is the step using the finiteness
of the declaration set.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge FiniteCopy Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
variable (X : (localSplit C K).FullSubcategory)

/-- Every intermediate coefficient-first preimage splits on each declaration piece. -/
theorem coeff_intermediate (Y : (coeffStage C K).test.FullSubcategory)
    (e : (coeffStage C K).refineCharts.obj Y ≅
      ((grid C K).first (horizontal C K) (vertical C K)).functor.obj X.obj)
    (i : K.Index) : split (theory (K.piece i)) (Y.obj.obj i) := by
  let F := ((grid C K).first (horizontal C K) (vertical C K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C K).first (horizontal C K) (vertical C K)).unitIso.symm.app X.obj
  exact FiniteCopy.bind C (split_transport C K g.symm X.property i)

/-- The intermediate declaration-first preimage splits simultaneously at
each open, with finite carriers for the native model on the whole vocabulary. -/
theorem decl_intermediate [Finite U.Retained]
    (Y : (declStage C K).test.FullSubcategory)
    (e : (declStage C K).refineCharts.obj Y ≅
      ((grid C K).second (horizontal C K) (vertical C K)).functor.obj X.obj)
    (a : C.I₀) : split (theory U) (Y.obj.obj a) := by
  let F := ((grid C K).second (horizontal C K) (vertical C K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C K).second (horizontal C K) (vertical C K)).unitIso.symm.app X.obj
  exact FiniteCopy.simultaneous K _ (fun i => split_transport C K g.symm X.property i a)

end SHIGURE.SheafGrid
