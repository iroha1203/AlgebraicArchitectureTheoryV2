import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter

/-! # Native copying context restriction at a chosen theory -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory DeclarationContext
open CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}}

/-- Read the whole component as a native context-name interpretation functor. -/
theorem contextChange_pointPullback {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) (i : J) :
    ((D.copyingContextChange inside R).app ⟨op i⟩).toFunctor =
      CopyingTheory.pullback (SetTheory.contextInterpretation (inside i)) R.unop :=
  (D.copyingContextChange_app inside R i).trans
    (SetTheory.contextInterpretation_copying (inside i) R.unop).symm

/-- Supported restriction supplies the original Cat functor square at the
actual chosen source and target rows. -/
theorem contextChange_square {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) {i l : J} (f : i ⟶ l) :
    (D.copyingModels V R).toPseudoFunctor'.map f.op.toLoc ≫
        (D.copyingContextChange inside R).app ⟨op i⟩ =
      (D.copyingContextChange inside R).app ⟨op l⟩ ≫
        (D.copyingModels U R).toPseudoFunctor'.map f.op.toLoc :=
  (D.copyingContextRowsAt R).square (homOfLE inside).op f.op

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
