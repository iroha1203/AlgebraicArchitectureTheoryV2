import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySimultaneous
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridComparison

/-! # Finite splittings on the two covers of Theorem 10.6

## Implementation notes

Finiteness is a condition on the labels of each native witness. Sections
on disconnected tests may form infinite sets. Restrict the splitting cover together with
its native witnesses. An open cover of the coefficient base need not
be finite, even when the set of retained declarations is finite.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge FiniteCopy Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Preserve the finite native model itself under base change of a splitting. -/
theorem pull_split (L : Theory.{u}) {T : Scheme.{u}} (f : T ⟶ S)
    {A : SheafStructure L.signature (Scheme.zariskiTopology.over S)} (h : split L A) :
    split L (restrictStructure f A) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B.pullback₁ f, fun i => ?_⟩
  obtain ⟨M,fin,⟨e⟩⟩ := hB i
  let g := (B.pullback₁ f).f i
  let p := B.pullbackHom f i
  have w : g ≫ f = p ≫ B.f i := (B.pullbackHom_map f i).symm
  refine ⟨M,fin,⟨?_⟩⟩
  exact eqToIso (restrictStructure_comp g f A) ≪≫
    eqToIso (congrArg (fun k => restrictStructure k A) w) ≪≫
    (eqToIso (restrictStructure_comp p (B.f i) A)).symm ≪≫
    (restrictStructureFunctor L.signature p).mapIso e ≪≫
    eqToIso (restrictConstantStructure p M.obj)

/-- Each cell is locally a copy of a native model with finite carriers. -/
def localSplit : ObjectProperty (Double C K) :=
  fun X => ∀ i a, split (theory (K.piece i)) (X.obj.obj i a)

/-- With finitely many declarations the same double family detects
simultaneous splitting of the whole structure. -/
theorem split_detect [Finite U.Retained] (A : Whole S U) :
    split (theory U) A ↔ localSplit C K ((coeffStage C K).restrict.obj A) := by
  rw [split_iff K]
  exact ⟨fun h i a => pull_split _ (C.f a) (h i), fun h i => FiniteCopy.bind C (h i)⟩

end SHIGURE.SheafGrid
