import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitSimultaneous
import Formal.SHIGURE.Part2.Recovery.LocalDisjunction

/-! # A finite table that cannot be read as one global function -/

noncomputable section
namespace SHIGURE.ConstSplit.Example
open AlgebraicGeometry CategoryTheory Opposite Copying

variable (k : Type) [CommRing k]

/-- On a product spectrum, return the Boolean label of the component. -/
def label : constantCarrier (productSpectrum k) Unit ⟶ constantCarrier (productSpectrum k) Bool :=
  ⟨{ app := fun U => ↾fun _ =>
       (productChoice k).comap ⟨U.unop.hom, U.unop.hom.continuous⟩
     naturality := by
       intro U V i
       ext a
       apply LocallyConstant.ext
       intro t
       exact congrArg (productChoice k) (congrArg (fun j : V.unop.left ⟶ productSpectrum k => j t)
         (Over.w i.unop).symm) }⟩

/-- Each open fiber gives the indicated constant function. -/
theorem on_open (b : Bool) :
    pull (productChoiceOpens k b).ι (label k) =
      constantCarrierMap (productChoiceOpens k b).toScheme (fun _ : Unit => b) := by
  ext U a
  apply LocallyConstant.ext
  intro t
  exact productChoice_onOpen k b (U.unop.hom t)

/-- The two maps cannot be replaced by one global native map, although both
source and target are finite constant sheaves. -/
theorem contrast [Nontrivial k] :
    (∀ b, pull (productChoiceOpens k b).ι (label k) =
      constantCarrierMap (productChoiceOpens k b).toScheme (fun _ : Unit => b)) ∧
    ¬ ∃ f : Unit → Bool, label k = constantCarrierMap (productSpectrum k) f := by
  refine ⟨on_open k, ?_⟩
  rintro ⟨f, hf⟩
  exact productChoice_notConstant k (f ()) (congrArg (fun m => table m ()) hf)

/-- The computed simultaneous cover gives the same component labels as
the two explicit fibers. -/
theorem computed (s : productSpectrum k) :
    let R := tableCover (fun _ : Unit => label k)
    pull (R.f s) (label k) = constantCarrierMap (R.X s) (fun _ => productChoice k s) :=
  simultaneous (fun _ : Unit => label k) s ()

end SHIGURE.ConstSplit.Example
