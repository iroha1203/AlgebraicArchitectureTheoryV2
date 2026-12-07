import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContextTotal

/-! # Actual state readout of fixed theory context transport -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained

open CategoryTheory SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The actual state is the restricted original fixed map composed with
the χ transport from the selected fixed-model naturality square. -/
theorem contextTotal_state {A B : TotalCategory (semantics R.large D)} (g : A ⟶ B) :
    HEq ((R.contextTotal D).map g).fiber (StrictSetRowTransport.stateValue (R.contextRowChange D) g) :=
  heq_of_eq (StrictSetRowTransport.state (R.contextRowChange D) g)

end SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained
