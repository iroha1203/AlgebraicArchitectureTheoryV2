import Formal.SHIGURE.Part3.SemanticChanges.CopyingSharedCarrierIdentity
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalTransport
import Formal.SHIGURE.Part3.SemanticChanges.StrictTotalFiberTransport

/-! # Shared carrier identities under native coefficient change -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory DeclarationContext
open CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}}

/-- For a closed context family of Setup 7.1, these inclusions name the shared signature of
Construction 7.5 in each selected theory. -/
abbrev SharedNames (U : D.ClosedContextFamily) (K : Signature.{u}) :=
  (i : J) → Subsignature K (Selected.theory (U.val i)).signature

/-- Read the original whole native fiber arrow and test its actual shared carriers. -/
def FixesShared {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (f : A ⟶ B) : Prop :=
  HasSharedIdentity (names A.base) f.fiber

/-- The native total coefficient functor is the map of the original strict row change. -/
private theorem coefficientTotal_eq_change {U : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
    (b : R ⟶ S) :
    coefficientTotal D U b = Pseudofunctor.CoGrothendieck.map ((D.copyingContextRows U).change b) := rfl

/-- The coefficient functor preserves the shared identities on every original
total arrow, using both the original state map and the native interchange. -/
theorem coefficientTotal_fixesShared {U : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
    (b : R ⟶ S) (names : SharedNames D U K)
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} {f : A ⟶ B}
    (hf : FixesShared D names f) :
    FixesShared D names ((coefficientTotal D U b).map f) := by
  let rows := D.copyingContextRows U
  let P (i : J) {M N : (rows.row S).obj (op i)} (g : M ⟶ N) : Prop :=
    HasSharedIdentity (names i) g
  have append (i : J) {M N L : (rows.row S).obj (op i)} (g : M ⟶ N) (e : N = L)
      (hg : P i g) : P i (g ≫ eqToHom e) :=
    HasSharedIdentity.comp hg (HasSharedIdentity.of_model_eq e)
  have point :
      ((rows.change b).app ⟨op A.base⟩).toFunctor =
        Copying.restrictCopyingCoefficients (Selected.theory (U.val A.base)) b.unop :=
    D.copyingContextFamily_coefficientChange U b A.base
  have native := HasSharedIdentity.of_functor_eq point (g := f.fiber)
    (HasSharedIdentity.coefficient b.unop (show HasSharedIdentity (names A.base) f.fiber from hf))
  rw [coefficientTotal_eq_change]
  exact rows.change_preservesFiber b P append f native

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
