import Formal.SHIGURE.Part2.Recovery.ConstantMaps
import Formal.SHIGURE.Part2.Realizations.ZariskiModels

/-!
# Reading constant carriers on possibly disconnected schemes

## Implementation notes

Section 10.1 asks for a single cover on which the tables are constant.
Reading a map at one chosen point of the base would require an additional
connectedness argument. We instead retain the locally constant output for
each input, and prove that its point values determine the map on every test.
-/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}

/-- The output on the constant input at the identity test. -/
def table (f : constantCarrier S X ⟶ constantCarrier S Y) (x : X) : LocallyConstant S Y :=
  f.val.app (op (Over.mk (𝟙 S))) (LocallyConstant.const S x)

/-- The underlying map at a specified point, with no choice of connected component. -/
def read (f : constantCarrier S X ⟶ constantCarrier S Y) (s : S) (x : X) : Y :=
  table f x s

/-- Restrict a map of constant carriers to a new coefficient scheme. -/
abbrev pull (g : T ⟶ S) (f : constantCarrier S X ⟶ constantCarrier S Y) :
    constantCarrier T X ⟶ constantCarrier T Y :=
  (Scheme.zariskiTopology.overMapPullback (Type u) g).map f

/-- The pointwise map is the original function for a constant map. -/
theorem read_constant (f : X → Y) (s : S) : read (constantCarrierMap S f) s = f := rfl

/-- Reading after a change of coefficients reads at the image point. -/
theorem read_pull (g : T ⟶ S) (f : constantCarrier S X ⟶ constantCarrier S Y) (t : T) :
    read (pull g f) t = read f (g t) := by
  let U := (Over.map g).obj (Over.mk (𝟙 T))
  let i : U ⟶ Over.mk (𝟙 S) := Over.homMk U.hom (by simp)
  funext x
  have e := FunctorToTypes.naturality _ _ f.val i.op
    (nativeState S (Over.mk (𝟙 S)) x)
  exact congrArg (fun c : LocallyConstant T Y => c t) e

end SHIGURE.ConstSplit
