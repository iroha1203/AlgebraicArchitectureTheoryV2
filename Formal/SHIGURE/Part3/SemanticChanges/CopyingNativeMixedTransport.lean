import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeContextTransport
import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeMixedReadout

/-! The actual coefficient and supported context operations commute on referenced models. -/

open AlgebraicGeometry CategoryTheory

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

open DeclarationContext.Selected OriginalPartII

private theorem copyingMixedModels {P : PrimitivePresentation.{u}} {X Y : DeclarationContext P}
    (inside : X ≤ Y) {S T : Scheme.{u}} (p : T ⟶ S) :
    Copying.restrictCopyingPresentation inside S ⋙ Copying.restrictCopyingCoefficients (theory X) p =
      Copying.restrictCopyingCoefficients (theory Y) p ⋙ Copying.restrictCopyingPresentation inside T :=
  Functor.ext_of_iso (Copying.restrictCopyingPresentation_changeIso inside p) (fun _ => rfl) (fun _ => rfl)

variable {J : Type j} [Category.{jh} J] (D : TheoryPresentationData.{u,j,jh} (WithInitial J))
variable (injective : ∀ a : J, Function.Injective (D.representative (WithInitial.homTo a)).onSort)
variable {X Y : D.Ctx} (inside : X ≤ Y) {S T : Scheme.{u}} (p : T ⟶ S)
variable (M : CopyingTheory.Models (theory (Y.val WithInitial.star)) S)

/-- At each permitted theory, the two orders of actual transport agree
on references and all native model maps. The final reference model is
identified by the original coefficient/context square at the fixed theory. -/
theorem copyingNativeMixedSquare (a : J) :
    let P := D.copyingContextModels injective inside S
    let Q := (D.copyingContextInclusions injective X).coefficientModels p
    let P' := (D.copyingContextInclusions injective Y).coefficientModels p
    let Q' := D.copyingContextModels injective inside T
    let c : P.fixed ⋙ Q.fixed = P'.fixed ⋙ Q'.fixed := copyingMixedModels (inside WithInitial.star) p
    P.lift (Iso.refl (P.fixed.obj M)) a ⋙ Q.lift (Iso.refl (Q.fixed.obj (P.fixed.obj M))) a =
      P'.lift (Iso.refl (P'.fixed.obj M)) a ⋙ Q'.lift (eqToIso (Functor.congr_obj c M).symm) a := by
  dsimp only
  apply referenceMap_mixed_square
  · exact copyingMixedModels (inside (WithInitial.of a)) p
  · exact copyingMixedModels (inside WithInitial.star) p


/-- The mixed coefficient/context operation is a modification on the
actual strict native theory semantics, before evaluating their symbols. -/
def copyingNativeMixedModification :=
  let P := D.copyingContextModels injective inside S
  let Q := (D.copyingContextInclusions injective X).coefficientModels p
  let P' := (D.copyingContextInclusions injective Y).coefficientModels p
  let Q' := D.copyingContextModels injective inside T
  let c : P.fixed ⋙ Q.fixed = P'.fixed ⋙ Q'.fixed := copyingMixedModels (inside WithInitial.star) p
  NativeTheoryPullbacks.mixedModification P Q P' Q'
    (Iso.refl (P.fixed.obj M)) (Iso.refl (Q.fixed.obj (P.fixed.obj M)))
    (Iso.refl (P'.fixed.obj M)) (eqToIso (Functor.congr_obj c M).symm)
    (D.copyingNativeMixedSquare injective inside p M)

/-- Both orders of context and coefficient transport carry the actual
six-equation comparison presentation, including all its comparison maps. -/
def copyingNativeMixedReadout :=
  let P := D.copyingContextModels injective inside S
  let Q := (D.copyingContextInclusions injective X).coefficientModels p
  let P' := (D.copyingContextInclusions injective Y).coefficientModels p
  primitiveMixedReadout
    ((D.copyingContextInclusions injective Y).mode S M)
    ((D.copyingContextInclusions injective X).mode S (P.fixed.obj M))
    ((D.copyingContextInclusions injective Y).mode T (P'.fixed.obj M))
    ((D.copyingContextInclusions injective X).mode T (Q.fixed.obj (P.fixed.obj M)))
    _ _ _ _ (D.copyingNativeMixedModification injective inside p M)

/-- The same comparison at every vertex of every finite chain. -/
def copyingNativeMixedNerve (n : ℕ) :=
  nerveMixedReadout _ _ _ _
    (D.copyingNativeMixedModification injective inside p M) n

end SHIGURE.SemanticChanges.TheoryPresentationData
