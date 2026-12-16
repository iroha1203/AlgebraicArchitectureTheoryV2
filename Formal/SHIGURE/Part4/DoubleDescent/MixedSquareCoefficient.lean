import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample
import Formal.SHIGURE.Part2.Recovery.SheafTransitions

/-!
# Coefficient descent for the two labels in Example 10.5

## Implementation notes

Both contexts use the same family of sheaves. Using `SheafCharts` on
the given cover retains the two projections of every fiber product.
Checking the identities only on the labels would miss the comparisons
between lifts of a common test in the cocycle law.
-/

noncomputable section
namespace SHIGURE.MixedSquare.Example
open AlgebraicGeometry CategoryTheory Copying ConstSplit

variable {S T : Scheme.{0}}

/-- The first context identification in Example 10.5 remains the identity
under any restriction, in particular along the first projection. -/
theorem pull_identity (f : T ⟶ S) :
    pull f (𝟙 (two S)) = 𝟙 (two T) :=
  (Scheme.zariskiTopology.overMapPullback (Type 0) f).map_id (two S)

/-- The second context identification in Example 10.5 exchanges the labels
pointwise, so its restriction along any map acts by the same exchange. -/
theorem pull_swap (f : T ⟶ S) :
    pull f (swap S).hom = (swap T).hom := rfl

variable (C : Scheme.OpenCover.{0} S)

/-- The coefficient charts of either context in Example 10.5 use the
constant two-point sheaf on each member of the given open cover. -/
def coeffCharts : SheafCharts C where
  chart i := two (C.X i)
  transition i j := Iso.refl (two (CoverOverlap C i j))

/-- On each overlap in Example 10.5 the coefficient identification
is the identity in both directions. -/
theorem coeffCharts_transition (i j : C.I₀) :
    (coeffCharts C).transition i j = Iso.refl (two (CoverOverlap C i j)) := rfl

/-- The forward map of each coefficient edge for equation (10.1). -/
theorem coeffCharts_transition_hom (i j : C.I₀) :
    ((coeffCharts C).transition i j).hom = 𝟙 (two (CoverOverlap C i j)) := rfl

/-- On any common test, the two lift comparisons in `transitionAt`
preserve every locally constant section of the two-point sheaf. -/
theorem coeffCharts_transitionAt {i j : C.I₀} {V : Over S}
    (a : CoverLift C i V) (b : CoverLift C j V) (x : LocallyConstant V.left Bool) :
    (coeffCharts C).transitionAt a b x = x := by
  apply LocallyConstant.ext
  intro p
  rfl

/-- The coefficient direction in Example 10.5 satisfies the diagonal and
triple-overlap laws on any open cover, independently of the context maps. -/
theorem coeffCharts_coherent : (coeffCharts C).Coherent := by
  refine ⟨fun a x => coeffCharts_transitionAt C a a x, fun a b c x => ?_⟩
  rw [coeffCharts_transitionAt C a b x, coeffCharts_transitionAt C b c x,
    coeffCharts_transitionAt C a c x]

end SHIGURE.MixedSquare.Example
