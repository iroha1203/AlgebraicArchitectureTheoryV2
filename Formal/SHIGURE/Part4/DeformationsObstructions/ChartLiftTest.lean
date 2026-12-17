import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresentationLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedTest

/-! # An ambient lift with no solution on the relative chart -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver Core.Constants
namespace Test
open SquareZero
namespace AmbientTest

/-- The two named loops form a finite generating set. -/
local instance loops : Finite (Edge Unit) := by
  change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
  infer_instance

/-- There is a single comparison. -/
local instance faces : Finite (compareWith forward).F := inferInstanceAs (Finite Unit)

/-- The common vertex is free. -/
local instance free : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- The common vertex has a finite basis. -/
local instance finite : ∀ x, Module.Finite ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Finite ℤ ℤ)


/-- The ambient space has a lift of the specified point even though the
point on the chart admits no lift with the prescribed comparison. -/
theorem ambient_only :
    let v := doubled.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
    let x := (doubled.constants loose).point v
    letI := x.toRingHom.toAlgebra
    letI := (modTwo.comp x).toRingHom.toAlgebra
    let f := Chart.based modTwo x
    let c := universal signs (compareWith forward) loose
    let y := Comparison.point f doubled (doubled.fixed_value loose v) (universal_valid _ _ _)
    letI := y.toAlgebra
    Nonempty ((quotientGenerators c.relations).toExtension.Hom
      (Algebra.Extension.ofSurjective f (ZMod.castHom_surjective (by decide : 2 ∣ 4)))) ∧
    IsEmpty (PointChart.Space doubled) := by
  intro v x f c y
  letI := x.toRingHom.toAlgebra
  letI := (modTwo.comp x).toRingHom.toAlgebra
  letI := y.toAlgebra
  letI : IsScalarTower (FixedRing signs (compareWith forward) loose) c.Ring (ZMod 2) :=
    IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
  refine ⟨⟨?_⟩,PointChart.obstructed⟩
  exact Comparison.presentationLift f doubled (doubled.fixed_value loose v)
    (universal_valid _ _ _) (ZMod.castHom_surjective (by decide : 2 ∣ 4)) rfl

end AmbientTest
end Test

end SHIGURE.AffineReduction
