import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeApplications

/-! # Tensor restrictions on coefficient charts and their overlaps

## Implementation notes

Use the partial models on all overlaps. Each of the two projections
exchanges with a selection of declarations by its own flat comparison.
The two exchanges are both needed in the mixed square of Definition 10.4.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorBridge TensorAxis
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} (h : V ≤ U)
attribute [local instance] flat_fst flat_snd flat_member

/-- Retain the chosen declarations and all their domains over each chart. -/
def onCharts : Charts (signature U) C ⥤ Charts (signature V) C :=
  Functor.pi fun i => keep h (C.X i)

/-- The same selection over each geometric overlap. -/
def onPairs : Overlaps (signature U) C ⥤ Overlaps (signature V) C :=
  Functor.pi fun z => keep h (pullback (C.f z.1) (C.f z.2))

/-- Restrict a coefficient transition without assuming either descent equation. -/
def reduct :
    Transition.Change (source (signature U) C) (target (signature U) C)
      (source (signature V) C) (target (signature V) C) (onCharts C h) (onPairs C h) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole (C.X i) U) z.1)
      (TensorAxis.exchange (pullback.fst (C.f z.1) (C.f z.2)) h),
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole (C.X i) U) z.2)
      (TensorAxis.exchange (pullback.snd (C.f z.1) (C.f z.2)) h)⟩

/-- The original coefficient equations are detected on all the pieces
of the declaration cover in Theorem 10.6. -/
theorem coherent_iff_pieces (K : DeclarationCover U) (A : Raw (signature U) C) :
    coherent (signature U) C A ↔ ∀ i, coherent (signature (K.piece i)) C
      ((reduct C (K.subset i)).move A) :=
  TensorDomains.coefficient_tests K C.f ((underlying (signature U) C).obj A)

end SHIGURE.DomainCover.Nerve
