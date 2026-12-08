import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedTransportIsoLift

/-! # The lifted Copying comparison retains the whole equality transport -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {newData : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- A fixed comparison is equality transport whenever its whole forgotten comparison is. -/
theorem FixedTotal.reflectsIsoHomTransport {A : Type*} [Category* A]
    {L M : A ⥤ FixedTotal D large newData} (e : L ≅ M)
    (h : isoHomTransport (Functor.isoWhiskerRight e (FixedTotal.forget D large newData))) :
    isoHomTransport e := by
  intro X
  obtain ⟨p, hp⟩ := h X
  let q : L.obj X = M.obj X := Subtype.ext p
  refine ⟨q, ?_⟩
  apply FixedTotal.hom_ext
  rw [eqToHom_map]
  exact hp

/-- The original native equality comparisons remain equality comparisons in the fixed category. -/
theorem FixedTotal.liftNativeNatIso_transport
    {L M : FixedTotal D small data ⥤ FixedTotal D large newData}
    {F G : TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels V S).toPseudoFunctor'}
    (left : L ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ F)
    (right : M ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ G)
    (e : F ≅ G) (transport : isoHomTransport e) :
    isoHomTransport (FixedTotal.liftNativeNatIso D left right e transport) := by
  apply FixedTotal.reflectsIsoHomTransport D
  rw [FixedTotal.liftNativeNatIso_forget]
  exact isoHomTransport_trans (isoHomTransport_eqToIso left)
    (isoHomTransport_trans (isoHomTransport_whiskerLeft (FixedTotal.forget D small data) transport)
      (isoHomTransport_eqToIso right.symm))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
