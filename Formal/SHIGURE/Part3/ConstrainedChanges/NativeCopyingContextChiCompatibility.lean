import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingJointTotalComparisons

/-! # The same native Copying interchange in the fixed and decorated consumers -/

universe u v j h
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor NativeCopyingTotalCellReadout
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J]

/-- Both total lifts act by the same model-fiber inclusion on each component of a single native modification. -/
private theorem totalHomMap_mapIso_eq {F G : TheorySemantics.{j,h,u,v} J}
    {α β : F ⟶ G} (e : α ≅ β) :
    (totalHomMap F G).mapIso e = TotalModificationTransport.mapModificationIso e := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rfl

/-- The existing decorated total lift retains equality transport of its original model square. -/
private theorem totalSquare_transport {A B C E : TheorySemantics.{j,h,u+1,u+1} J}
    (α : A ⟶ B) (β : B ⟶ E) (γ : A ⟶ C) (δ : C ⟶ E) (square : α ≫ β ≅ γ ≫ δ)
    (native : ∀ i, ∃ p : ((α ≫ β).app ⟨op i⟩).toFunctor = ((γ ≫ δ).app ⟨op i⟩).toFunctor,
      TotalModificationTransport.nativeIso square i = eqToIso p) :
    isoHomTransport (totalSquare α β γ δ square) := by
  unfold totalSquare
  rw [totalHomMap_mapIso_eq]
  exact isoHomTransport_trans (totalMapComp_inv_transport α β)
    (isoHomTransport_trans (totalModification_transport square native) (totalMapComp_transport γ δ))

/-- The decorated Copying cell retains the original equality of the coefficient and context functors. -/
private theorem copyingContextScalarChi_transport (D : SetTheory.ChosenInterpretations.{u} J)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    isoHomTransport (copyingContextScalarChi D inside b) := by
  have native := isoMk_native_transport
    (F := (D.copyingModels V R).toPseudoFunctor') (G := (D.copyingModels U S).toPseudoFunctor')
    (α := D.copyingContextChange inside R ≫ (D.copyingContextRows U).change b)
    (β := (D.copyingContextRows V).change b ≫ D.copyingContextChange inside S)
    (copyingContextScalarComponent D inside b)
    (fun {i m} h => (copyingContextScalarModification D inside b).hom.as.naturality h)
  exact totalSquare_transport (D.copyingContextChange inside R) ((D.copyingContextRows U).change b)
    ((D.copyingContextRows V).change b) (D.copyingContextChange inside S)
    (copyingContextScalarModification D inside b) native

/-- The fixed and decorated Copying consumers have the same whole native coefficient/context comparison. -/
theorem coefficientContextIso_eq_copyingContextScalarChi (D : SetTheory.ChosenInterpretations.{u} J)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    NativeCopyingTotalConsumers.coefficientContextIso D inside b = copyingContextScalarChi D inside b :=
  isoHomTransport_unique (NativeCopyingTotalConsumers.coefficientContext_app_eqToHom D inside b)
    (copyingContextScalarChi_transport D inside b)

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
