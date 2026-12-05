import Formal.SHIGURE.Part3.SemanticChanges.SetAuxiliaryPartialContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics

/-! # The same auxiliary partial translation in native copying models

The actual supported set interpretation is passed unchanged to the existing
copying pullback. Its native domain and value graph use both original selected
partial derivations, and every native preserving sheaf map is retained.
-/

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace SHIGURE.SemanticChanges.SetTheory.AuxiliaryPartialExamples

open SHIGURE.Copying DeclarationContext

/-- The native copying functor consumes exactly the selected original set interpretation. -/
def nativeCopyingPullback (B : Scheme.{0}) :
    CopyingTheory.Models (Selected.theory (targetContext true)) B ⥤
      CopyingTheory.Models (Selected.theory sourceContext) B :=
  CopyingTheory.pullback restricted B

/-- The whole source sheaf structure is the native evaluation of that same actual selected interpretation. -/
theorem nativeCopying_obj (B : Scheme.{0})
    (A : CopyingTheory.Models (Selected.theory (targetContext true)) B) :
    ((nativeCopyingPullback B).obj A).obj = CopyingTheory.structurePullback restricted A := rfl

/-- All native sheaf maps retain their original component at the interpreted sort. -/
theorem nativeCopying_map_onSort (B : Scheme.{0})
    {A E : CopyingTheory.Models (Selected.theory (targetContext true)) B} (f : A ⟶ E)
    (s : Selected.SortName sourceContext) :
    ((nativeCopyingPullback B).map f).hom.onSort s = f.hom.onSort (restricted.onSort s) := rfl

/-- The actual native partial domain is the interpretation of the same selected named domain formula. -/
theorem nativeCopying_domain (B : Scheme.{0})
    (A : CopyingTheory.Models (Selected.theory (targetContext true)) B) :
    ((nativeCopyingPullback B).obj A).obj.partialDomain selectedPartial =
      CopyingTheory.predicate restricted A (restricted.translation.partialDomain selectedPartial) := rfl

/-- Both selected original domain proofs control the native domain/value equivalence at every open. -/
theorem nativeCopying_partial_graph (B : Scheme.{0})
    (A : CopyingTheory.Models (Selected.theory (targetContext true)) B) (U : (Over B)ᵒᵖ)
    (xs : (sheafTuple (A.obj.carrier ∘ restricted.onSort)
      ((Selected.signature sourceContext).partialArity selectedPartial).inputs).val.obj U) :
    xs ∈ (CopyingTheory.predicate restricted A
      (restricted.translation.partialDomain selectedPartial)).carrier.obj U ↔
      ∃! y, CopyingTheory.Graph restricted A (.partialOp selectedPartial) U xs y :=
  CopyingTheory.partial_graph restricted A selectedPartial U xs

/-- The actual native partial value realizes precisely that original compound term graph. -/
theorem nativeCopying_partial_value_graph (B : Scheme.{0})
    (A : CopyingTheory.Models (Selected.theory (targetContext true)) B) (U : (Over B)ᵒᵖ)
    (xs : (CopyingTheory.predicate restricted A
      (restricted.translation.partialDomain selectedPartial)).toSheaf.val.obj U) :
    CopyingTheory.Graph restricted A (.partialOp selectedPartial) U xs.val
      ((((nativeCopyingPullback B).obj A).obj.partialValue selectedPartial).val.app U xs) :=
  ((CopyingTheory.partial_graph restricted A selectedPartial U xs.val).mp xs.property).exists.choose_spec

/-- Coefficient restriction commutes with the whole native copying functor on all models and arrows. -/
theorem nativeCopying_coefficient {B B' : Scheme.{0}} (f : B' ⟶ B) :
    nativeCopyingPullback B ⋙ restrictCopyingCoefficients (Selected.theory sourceContext) f =
      restrictCopyingCoefficients (Selected.theory (targetContext true)) f ⋙ nativeCopyingPullback B' :=
  CopyingTheory.coefficient_square restricted f

/-- The concrete integer model gives an actual locally split target copying model. -/
def nativeCopyingIntegerModel : CopyingTheory.Models (Selected.theory (targetContext true))
    (Spec (CommRingCat.of ℤ)) :=
  (constantCopyingModelFunctor (Selected.theory (targetContext true)) ℤ).obj selectedIntegerModel

/-- Apply the same actual selected interpretation to the concrete native copying model. -/
def nativeCopyingIntegerPullback : CopyingTheory.Models (Selected.theory sourceContext)
    (Spec (CommRingCat.of ℤ)) :=
  (nativeCopyingPullback (Spec (CommRingCat.of ℤ))).obj nativeCopyingIntegerModel

end SHIGURE.SemanticChanges.SetTheory.AuxiliaryPartialExamples
