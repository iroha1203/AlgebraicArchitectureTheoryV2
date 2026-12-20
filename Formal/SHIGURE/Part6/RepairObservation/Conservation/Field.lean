import Formal.SHIGURE.Part6.RepairObservation.Conservation.Complex
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Image
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Comparison
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Dimension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension conservation in the actual complex, Theorem 21.17

## Implementation notes

Only the full edge space is assumed finite-dimensional. Its quotients
supply finite-dimensionality of cohomology and of each frozen coordinate,
even if some unrelated coefficient spaces are infinite-dimensional.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
open Module
variable (H : Frame K R)
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
variable [FiniteDimensional k (edges L (R := R) k Set.univ)]

/-- The full degree-one cohomology is a quotient of a subspace of the full edge space. -/
theorem finite_classes : FiniteDimensional k (classes L H k lin Set.univ) :=
  Module.Finite.of_surjective _ (fieldWhole L H k lin Set.univ).onto

/-- Theorem 21.17, written with the dimension of the whole frozen product. -/
theorem field_conservation :
    finrank k (Parameters L S k lin) +
      (finrank k (classes L H k lin Set.univ) - finrank k (classes L H k lin S)) +
      finrank k (Obstruction L S k lin) = finrank k (Values L S R) := by
  letI := finite_classes L H k lin
  exact sum (permission L (R := R) S k)
    (vertexD L k lin Set.univ).range (edgeD L k lin Set.univ).ker
    (fieldWhole L H k lin Set.univ).le (includeClasses L (Set.subset_univ S) H k lin)
    (includeClasses_injective L (Set.subset_univ S) H k lin)
    (fieldParameters L S k lin) (fieldClass L S H k lin)
    (defectEquiv (permission L (R := R) S k) (edgeD L k lin Set.univ))
    (frozenField L (R := R) S k)

/-- Each frozen coordinate is a quotient of the original full edge space. -/
theorem finite_coordinate (e : Frozen L S) :
    FiniteDimensional k (R.A e.val.val.2.1) := by
  letI : FiniteDimensional k (Values L S R) :=
    Module.Finite.of_surjective (restrictLinear L (R := R) S k) (restrictFrozen_onto L S R)
  exact Module.Finite.of_surjective (LinearMap.proj e : Values L S R →ₗ[k] _)
    (LinearMap.proj_surjective e)

/-- Theorem 21.17, with one summand for each frozen target and the third
term written as the dimension of the residual defect. -/
theorem dimension [Fintype (Frozen L S)] :
    finrank k (Parameters L S k lin) +
      (finrank k (classes L H k lin Set.univ) - finrank k (classes L H k lin S)) +
      finrank k (Obstruction L S k lin) = ∑ e : Frozen L S, finrank k (R.A e.val.val.2.1) := by
  letI : ∀ e : Frozen L S, FiniteDimensional k (R.A e.val.val.2.1) :=
    finite_coordinate L (R := R) S k
  exact (field_conservation L S H k lin).trans
    (Module.finrank_pi_fintype k (M := fun e : Frozen L S => R.A e.val.val.2.1))

end SHIGURE.Ariadne.Conservation
