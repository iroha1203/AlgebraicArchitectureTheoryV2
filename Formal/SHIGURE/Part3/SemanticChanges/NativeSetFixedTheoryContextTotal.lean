import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContext
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryRowTransport

/-! # Actual total transport in a supported fixed theory context -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained

open CategoryTheory Opposite SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The whole actual supported context transport on total fixed-model theory changes. -/
def contextTotal :
    TotalCategory (semantics R.large D) ⥤ TotalCategory (semantics R.small D) :=
  StrictSetRowTransport.total (R.contextRowChange D)

/-- Its original interpretation index, including α and β when read on comparison endpoints, is unchanged. -/
theorem contextTotal_base {A B : TotalCategory (semantics R.large D)} (g : A ⟶ B) :
    ((R.contextTotal D).map g).base = g.base :=
  StrictSetRowTransport.base (R.contextRowChange D) g

end SHIGURE.SemanticChanges.NativeSetFixedTheory.Retained
