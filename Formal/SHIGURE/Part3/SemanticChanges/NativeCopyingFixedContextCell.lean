import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextPointSquare
import Formal.SHIGURE.Part3.SemanticChanges.StrictRowNaturalityTransport

/-! # The whole native copying context-name cell -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory DeclarationContext
open CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}}

/-- The equality transport in the original strict row is the entire chosen
context naturality cell, at the actual endpoint theory interpretations. -/
theorem contextChange_naturality_eqTransport {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) {i l : J} (f : i ⟶ l) :
    (D.copyingContextChange inside R).naturality f.op.toLoc =
      eqToIso (contextChange_square D inside R f) :=
  (D.copyingContextRowsAt R).change_naturality_eqTransport (homOfLE inside).op f.op.toLoc

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
