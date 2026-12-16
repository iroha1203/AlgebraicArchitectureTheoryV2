import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangePieces
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionDetect
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionExchange

/-! # Testing the expanded transitions of Definition 10.4 on declaration pieces

## Implementation notes

The unit and triple tests use the entire coefficient pseudofunctor
on expanded tensor structures. This allows the actual diagonal of an
fppf chart even if it is not flat. The restriction of the domain
conditions is a separate assertion on the original charts.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v w t a b c d
open DeclarationContext.Selected
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

open CoeffPairs.Nerve
variable {S : Scheme.{u}} {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S)

/-- Coefficient transitions on expanded symbols satisfy both equations
if and only if their restrictions to all declaration pieces do. -/
theorem coefficient_tests (A : Raw (TensorCover.models (expanded (signature U))) f) :
    CoeffPairs.Nerve.valid (TensorCover.models (expanded (signature U))) f A ↔
      ∀ i, CoeffPairs.Nerve.valid (TensorCover.models (expanded (signature (K.piece i)))) f
        (((pieces K i).reduct f).move A) :=
  DiagramRestriction.valid_iff_joint (pieces K) f (pieces_faithful K) A

/-- The comparison fixes each selected module, including domains and frames. -/
theorem coefficient_exchange (A : Presentation S (signature U)) (i : K.Index) (a : ι)
    (s : Sorts (signature (K.piece i))) :
    (((DiagramRestriction.jointExchange (pieces K) f).hom.app A).app i a).hom.onSort s =
      𝟙 ((Scheme.Modules.pullback (f a)).obj
        (A.obj.carrier (sortMap (SheafBridge.inclusion (K.subset i)) s))) := rfl

end SHIGURE.TensorDomains
