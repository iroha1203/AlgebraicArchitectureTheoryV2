import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingAmbientContextCells
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence

/-! # Equality transport of the actual native Copying context cells -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- For Setting 7.1, a comparison built from strict functor equality acts by transport in the
context unit and composition proofs. -/
private theorem isoHomTransport_eqToIso {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (same : L = M) : isoHomTransport (eqToIso same) :=
  NativeCopyingTotalCellReadout.isoHomTransport_eqToIso same

/-- Each whole context unit component is the transport of the original context equality. -/
theorem contextUnit_transport (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    isoHomTransport (contextUnit D U R) :=
  isoHomTransport_eqToIso (contextUnit_eq D U R)

/-- Each whole context compositor component is the transport of the original context equality. -/
theorem contextComposition_transport {U V W : D.ClosedContextFamily}
    (inside : V ≤ W) (smaller : U ≤ V) (R : Scheme.{u}ᵒᵖ) :
    isoHomTransport (contextComposition D inside smaller R) :=
  isoHomTransport_eqToIso (contextComposition_eq D inside smaller R)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
