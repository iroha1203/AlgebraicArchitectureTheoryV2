import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFill
import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating

/-! # Taking totals of a simplicial family of comparisons in C.1

## Implementation notes

For the absolute comparison we keep a simplicial direction while
totalizing the remaining two. Composing the alternating complex functor
with the same total functor as for the transitivity sequence lets both
augmentations be treated as natural transformations.
-/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u

open AlgebraicTopology Opposite Simplicial

/-- Take horizontal alternating faces and then the first-quadrant total. -/
def assemble (R : Type u) [CommRing R] :
    SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ) ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  alternatingFaceMapComplex _ ⋙ totalFunctor R

variable {R : Type u} [CommRing R]
    {X Y : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)} (f : X ⟶ Y)

/-- In a simplicial family the bidegree maps are the original components. -/
theorem assemble_component (i j : ℕ) :
    component ((alternatingFaceMapComplex _).map f) i j = ((f.app (op ⦋i⦌)).f j).hom := rfl

/-- The comparison for either augmentation of the further polynomial
resolution only requires checking the original column maps. -/
theorem assemble_quasiIso
    (hs : ∀ i j, Function.Surjective ((f.app (op ⦋i⦌)).f j))
    (hq : ∀ i, QuasiIso (f.app (op ⦋i⦌))) :
    QuasiIso ((assemble R).map f) :=
  totalMap_quasiIso ((alternatingFaceMapComplex _).map f) hs hq

end SHIGURE.Transitivity.Grid
