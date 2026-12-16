import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderSequence
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural

/-! # Coherence of finite chains of descent orders in Theorem 10.6

## Implementation notes

The endpoints determine the source and target functors. Listing only
the intermediate orders gives a well-typed composite even for the empty
list. Encoding adjacent swaps would require witnesses of adjacency,
which the comparison law for three arbitrary orders does not use.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder
open CategoryTheory
universe w u v a b k
variable {I : Type w} {A : Type u} [Category.{v} A] {D : Type a} [Category.{b} D]
  {R : A ⥤ D} [R.Full] [R.Faithful] (B : Sequence I → ∀ X : D, Reconstruction.Lift R X)

/-- Compose the comparisons of Theorem 10.6 using the reconstruction and
local identification chosen by each order for the same restriction functor. -/
def via : (s t : Sequence I) → List (Sequence I) →
    (Reconstruction.functor (B s) ≅ Reconstruction.functor (B t))
  | s, t, [] => Reconstruction.comparison (B s) (B t)
  | s, t, r :: rs => Reconstruction.comparison (B s) (B r) ≪≫ via r t rs

/-- The three-order law for a fully faithful restriction reduces any
composite in Theorem 10.6 to the direct comparison of the endpoints. -/
theorem via_eq (s t : Sequence I) (rs : List (Sequence I)) :
    via B s t rs = Reconstruction.comparison (B s) (B t) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [via, ih r, Reconstruction.comparison_trans]

/-- Order independence in Theorem 10.6 for any two chains of comparisons
preserving the given local identifications, including repeated orders. -/
theorem via_eq_via (s t : Sequence I) (rs ps : List (Sequence I)) :
    via B s t rs = via B s t ps :=
  (via_eq B s t rs).trans (via_eq B s t ps).symm

end SHIGURE.Transition.FiniteOrder
