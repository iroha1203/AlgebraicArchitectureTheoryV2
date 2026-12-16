import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySplit
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueRecover

/-! # Finite native frames from simultaneous Chapter 4 splittings -/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- One selected piece per retained declaration, including Law declarations. -/
def subcover (K : DeclarationCover U) : DeclarationCover U where
  Index := U.Retained
  piece d := K.piece (K.index d.property)
  subset d := K.subset (K.index d.property)
  covers h := ⟨⟨_, h⟩, K.mem_index h⟩

/-- Change presentation on the native side and on the sheaf side to enter
the pointwise assembly of Section 10.1. -/
def frames (K : DeclarationCover U) (X : Whole S U)
    (M : ∀ i, Model (theory (K.piece i)))
    (e : ∀ i, restrictDeclarations (namesOfLE (K.subset i)) X ≅ constantStructure S (M i).obj) :
    CopyGlue.Frames K (decompose X) where
  model i := writeModel (M i)
  chart i :=
    eqToIso (congrArg (fun N : Model (theory (K.piece i)) => constantStructure S N.obj)
      (read_write_model (M i))) ≪≫ (e i).symm ≪≫
    eqToIso (congrArg (restrictDeclarations (namesOfLE (K.subset i))) (realize_decompose X).symm) ≪≫
    eqToIso (SheafSupport.restrict_eq (K.subset i) (decompose X))

/-- The native carrier bound passes to these exact frames. -/
theorem frames_finite (K : DeclarationCover U) (X : Whole S U)
    (M : ∀ i, Model (theory (K.piece i)))
    (e : ∀ i, restrictDeclarations (namesOfLE (K.subset i)) X ≅ constantStructure S (M i).obj)
    (h : ∀ i s, Finite ((M i).obj.carrier s)) (i : K.Index) (s : SortName (K.piece i)) :
    Finite (((frames K X M e).model i).obj.carrier s.val) := by
  change Finite ((readModel (writeModel (M i))).obj.carrier s)
  rw [read_write_model]
  exact h i s

end SHIGURE.FiniteCopy
