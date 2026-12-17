import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLiftTest

/-! # Conormal evaluation on the doubled path of Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open Ariadne Quiver Core.Constants SquareZero
namespace Test.AmbientTest

attribute [local instance] loops faces free finite

/-- For the square-zero reduction modulo two, the reference lift detects
the prescribed translation by two. The zero functional kills the same face. -/
theorem conormal_detects :
    let v := doubled.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
    let x := (doubled.constants loose).point v
    letI := x.toRingHom.toAlgebra
    letI := (modTwo.comp x).toRingHom.toAlgebra
    let f := Chart.based modTwo x
    let c := universal signs (compareWith forward) loose
    let y := Comparison.point f doubled (doubled.fixed_value loose v) (universal_valid _ _ _)
    letI := y.toAlgebra
    letI : IsScalarTower (FixedRing signs (compareWith forward) loose) c.Ring (ZMod 2) :=
      IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
    let hp : Function.Surjective f := ZMod.castHom_surjective (by decide : 2 ∣ 4)
    let e := c.conormal f hp (universal_valid _ _ _) square
    let F := Comparison.presentationLift f doubled (doubled.fixed_value loose v)
      (universal_valid _ _ _) hp rfl
    (e (Algebra.Extension.Cotangent.map F)).val.val () ≠ 0 ∧ (e 0).val.val () = 0 := by
  intro v x f c y hp e F
  letI := x.toRingHom.toAlgebra
  letI := (modTwo.comp x).toRingHom.toAlgebra
  letI := y.toAlgebra
  letI : IsScalarTower (FixedRing signs (compareWith forward) loose) c.Ring (ZMod 2) :=
    IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
  refine ⟨fun h => actual ?_, ?_⟩
  · exact (congrFun (Comparison.primitive f doubled (doubled.fixed_value loose v)
      (universal_valid _ _ _) hp square rfl) ()).symm.trans h
  · exact congrArg (fun z => z.val.val ()) (map_zero e)

end Test.AmbientTest
end SHIGURE.AffineReduction
