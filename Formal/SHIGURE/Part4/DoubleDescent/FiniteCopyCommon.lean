import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyFrames

/-! # Simultaneous finite frames on a common Zariski cover -/

namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge ConstSplit

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- For a finite family of declaration pieces, refine their splitting covers
simultaneously and retain the finite native carriers in the frames of Section 10.1. -/
theorem common (K : DeclarationCover U) [Finite K.Index] (X : Whole S U)
    (h : ∀ i, split (theory (K.piece i)) (restrictDeclarations (namesOfLE (K.subset i)) X)) :
    ∃ C : Scheme.OpenCover.{u} S, ∀ k : C.I₀,
      ∃ D : CopyGlue.Frames K (decompose (restrictStructure (C.f k) X)),
        ∀ i (s : SortName (K.piece i)), Finite ((D.model i).obj.carrier s.val) := by
  choose C hC using h
  choose N hN e using hC
  refine ⟨commonCover C, ?_⟩
  intro k
  let j := fun i => (commonRefinement C i).s₀ k
  let M := fun i => N i (j i)
  let Y : Whole ((commonCover C).X k) U := restrictStructure ((commonCover C).f k) X
  let chart : ∀ i, restrictDeclarations (namesOfLE (K.subset i)) Y ≅
      constantStructure ((commonCover C).X k) (M i).obj := fun i =>
    (eqToIso (restrictStructure_restrictDeclarations ((commonCover C).f k)
      (namesOfLE (K.subset i)) X)).symm ≪≫
      onCommon C (σ := fun a => (theory (K.piece a)).signature)
        (fun a => restrictDeclarations (namesOfLE (K.subset a)) X)
        (fun a b => (N a b).obj) (fun a b => (e a b).some) k i
  exact ⟨frames K Y M chart, frames_finite K Y M chart (fun i => hN i (j i))⟩

end SHIGURE.FiniteCopy
