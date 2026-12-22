import Formal.SHIGURE.Part2.Tensor.CoefficientPoints
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainTower

/-! # Coherence on the full submodule diagrams of Theorem 22.2a(1)

## Implementation notes

Every inclusion and partial-value square has already been established
for the two basic comparisons. Part 2's extensionality for diagram arrows
then reduces coherence to the same scalar identities on the carriers.
An equality only of underlying objects would not control the composites
of the prescribed comparison isomorphisms.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure
open scoped TensorProduct

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
  {A : Diagrams R σ}
  (S : Type u) [CommRing S] [Algebra R S]

/-- A unit in the first stage of a tower agrees with scalar extension of the unit
on the original diagram, for every permitted direct extension. -/
theorem unit_first (a : Allows S A) :
    (towerIso R S (keeps_unit A) a).hom =
      changeMap S ((allows_iff R S (keeps_unit A).2).mpr a) a (unitIso A).hom :=
  hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort
    (structureScalarTower_leftUnit (R := S) A.toTensorStructure)) s

/-- A unit at the second stage recovers the unit of the changed diagram. -/
theorem unit_second (a : Keeps S A) :
    (towerIso S S a a.2).hom = (unitIso (change S A a.2)).hom :=
  hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort
    (structureScalarTower_rightUnit (R := S) A.toTensorStructure)) s

/-- The unit comparison has the expected pointwise scalar multiplication
even when the original tensor carries proper specified submodules. -/
theorem unit_tmul (A : Diagrams R σ) (s : σ.SortType) (r : R) (x : A.carrier s) :
    ((unitIso A).hom.val s).hom (r ⊗ₜ[R] x) = r • x :=
  scalarUnit_tmul r x

variable (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The composition comparison on a pure tensor is multiplication by the
transported coefficient of the first extension. -/
theorem tower_tmul (a : Keeps S A) (b : Allows T A) (s : σ.SortType)
    (t : T) (v : S) (x : A.carrier s) :
    ((towerIso S T a b).hom.val s).hom (t ⊗ₜ[S] (v ⊗ₜ[R] x)) =
      (v • t) ⊗ₜ[R] x :=
  scalarTower_tmul t v x

variable (U : Type u) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- For three successive admissible extensions, comparison of the first pair
followed by comparison with the last one equals comparison in the other order.
All intermediate admissibility proofs come from the given prefix extensions. -/
theorem tower_three (a : Keeps S A) (b : Keeps T A) (c : Allows U A) :
    changeMap U
        ((allows_iff T U ((allows_iff S T a.2).mpr b.2)).mpr
          ((allows_iff S U a.2).mpr c))
        ((allows_iff T U b.2).mpr c) (towerIso S T a b.2).hom ≫
      (towerIso T U b c).hom =
    (towerIso T U ((keeps_iff S T a).mpr b) ((allows_iff S U a.2).mpr c)).hom ≫
      (towerIso S U a c).hom :=
  hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort
    (structureScalarTower_three (R := S) (S := T) (T := U) A.toTensorStructure)) s

end SHIGURE.Reconstruction.TensorDomains.Extension
