import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeContextTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeMixedReadout

/-! The actual coefficient and supported context operations commute on referenced models. -/

open AlgebraicGeometry CategoryTheory

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open DeclarationContext.Selected OriginalPartII


variable {k : Type u} [CommRing k] {J : Type j} [Category.{jh} J]
variable (D : Specified.ChosenTheoryDiagram (k := k) (WithInitial J))
variable (injective : ∀ a : J, Function.Injective (D.rep (WithInitial.homTo a)).program.onSort)
variable {X Y : D.Contexts} (inside : X ≤ Y) {S T : CommAlgCat.{u} k} (p : S ⟶ T)
variable (M : Specified.Models (Y.selected WithInitial.star).selected S)

/-- At each permitted theory, the two orders of actual transport agree
on references and all native model maps. The final reference model is
identified by the original coefficient/context square at the fixed theory. -/
theorem tensorNativeMixedSquare (a : J) :
    let P := tensorContextModels D injective inside S
    let Q := (tensorContextInclusions D injective X).coefficientModels p
    let P' := (tensorContextInclusions D injective Y).coefficientModels p
    let Q' := tensorContextModels D injective inside T
    let c : P.fixed ⋙ Q.fixed = P'.fixed ⋙ Q'.fixed := Specified.Context.coefficientSquare (inside WithInitial.star) p
    P.lift (Iso.refl (P.fixed.obj M)) a ⋙ Q.lift (Iso.refl (Q.fixed.obj (P.fixed.obj M))) a =
      P'.lift (Iso.refl (P'.fixed.obj M)) a ⋙ Q'.lift (eqToIso (Functor.congr_obj c M).symm) a := by
  dsimp only
  apply referenceMap_mixed_square
  · exact Specified.Context.coefficientSquare (inside (WithInitial.of a)) p
  · exact Specified.Context.coefficientSquare (inside WithInitial.star) p


/-- The mixed coefficient/context operation is a modification on the
actual strict native theory semantics, before evaluating their symbols. -/
def tensorNativeMixedModification :=
  let P := tensorContextModels D injective inside S
  let Q := (tensorContextInclusions D injective X).coefficientModels p
  let P' := (tensorContextInclusions D injective Y).coefficientModels p
  let Q' := tensorContextModels D injective inside T
  let c : P.fixed ⋙ Q.fixed = P'.fixed ⋙ Q'.fixed := Specified.Context.coefficientSquare (inside WithInitial.star) p
  NativeTheoryPullbacks.mixedModification P Q P' Q'
    (Iso.refl (P.fixed.obj M)) (Iso.refl (Q.fixed.obj (P.fixed.obj M)))
    (Iso.refl (P'.fixed.obj M)) (eqToIso (Functor.congr_obj c M).symm)
    (tensorNativeMixedSquare D injective inside p M)

/-- Both orders of context and coefficient transport carry the actual
six-equation comparison presentation, including all its comparison maps. -/
def tensorNativeMixedReadout :=
  let P := tensorContextModels D injective inside S
  let Q := (tensorContextInclusions D injective X).coefficientModels p
  let P' := (tensorContextInclusions D injective Y).coefficientModels p
  primitiveMixedReadout
    ((tensorContextInclusions D injective Y).mode S M)
    ((tensorContextInclusions D injective X).mode S (P.fixed.obj M))
    ((tensorContextInclusions D injective Y).mode T (P'.fixed.obj M))
    ((tensorContextInclusions D injective X).mode T (Q.fixed.obj (P.fixed.obj M)))
    _ _ _ _ (tensorNativeMixedModification D injective inside p M)

/-- The same comparison at every vertex of every finite chain. -/
def tensorNativeMixedNerve (n : ℕ) :=
  nerveMixedReadout _ _ _ _
    (tensorNativeMixedModification D injective inside p M) n

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
