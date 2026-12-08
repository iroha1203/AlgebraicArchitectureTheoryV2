import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChangeNerveCellTransport

/-! # Existing whole fixed nerve pasting cells preserve equality transport -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W V' : D.ClosedContextFamily} {R S T S' : Scheme.{u}ᵒᵖ}
  {names₀ : SharedNames D U K} {names₁ : SharedNames D V K} {names₂ : SharedNames D W K}
  {names₁' : SharedNames D V' K}
  {data₀ : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {data₁ : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
  {data₂ : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
  {data₁' : SheafStructure K (Scheme.zariskiTopology.over S'.unop)}

/-- The existing fixed nerve unit is equality transport whenever the underlying native unit is. -/
theorem fixedNerveAlongUnit_transport {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₀ data₀}
    {e : L ≅ 𝟭 _} (transport : isoHomTransport e) (n : ℕ) :
    isoHomTransport (fixedNerveAlongUnit D e n) :=
  isoHomTransport_trans (changeNerveMapIso_transport transport n) (changeNerveMapId_transport _ n)

variable {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₁ data₁}
  {M : FixedTotal D names₁ data₁ ⥤ FixedTotal D names₂ data₂}

/-- The existing fixed nerve compositor is equality transport whenever the underlying native compositor is. -/
theorem fixedNerveAlongComposition_transport {N : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₂ data₂}
    {e : L ⋙ M ≅ N} (transport : isoHomTransport e) (n : ℕ) :
    isoHomTransport (fixedNerveAlongComposition D e n) :=
  isoHomTransport_trans (isoHomTransport_symm (changeNerveMapComp_transport L M n))
    (changeNerveMapIso_transport transport n)

/-- The existing fixed nerve interchange is equality transport on the whole original simplex. -/
theorem fixedNerveAlongInterchange_transport
    {L' : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₁' data₁'}
    {M' : FixedTotal D names₁' data₁' ⥤ FixedTotal D names₂ data₂}
    {e : L ⋙ M ≅ L' ⋙ M'} (transport : isoHomTransport e) (n : ℕ) :
    isoHomTransport (fixedNerveAlongInterchange D e n) :=
  isoHomTransport_trans (isoHomTransport_symm (changeNerveMapComp_transport L M n))
    (isoHomTransport_trans (changeNerveMapIso_transport transport n)
      (changeNerveMapComp_transport L' M' n))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
