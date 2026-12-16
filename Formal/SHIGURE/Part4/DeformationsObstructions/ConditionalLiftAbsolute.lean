import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart
import Mathlib.Algebra.Algebra.Tower

/-!
# Absolute coordinates for the conditional chart of Corollary 8.9

## Implementation notes

The relative chart describes the two endpoint matrices after a coefficient
point has been chosen. Work over the original fixed ring so that the
coefficient point can also move. The comparison below keeps the original
chart and its inverse variables, avoiding a second presentation of it.
-/

noncomputable section
namespace SHIGURE.ConditionalLift
open ConstrainedChanges
universe u

variable {R A S U : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing U]
  [Algebra R A] [Algebra R S] [Algebra R U]
  (C : PolynomialEvaluationChart A)

/-- A candidate coefficient point and all the variable coordinates of the
conditional chart, with its equations and unit tests imposed. -/
abbrev Total (R S : Type u) [CommRing R] [CommRing S] [Algebra R A] [Algebra R S] :=
  Σ f : A →ₐ[R] S,
    letI := f.toRingHom.toAlgebra
    C.Point (R := S)

/-- Both the coefficient map and every identification entry determine the point. -/
theorem total_ext {x y : Total C R S} (hf : x.1 = y.1) (hz : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨f, z⟩ := x
  obtain ⟨g, w⟩ := y
  change f = g at hf
  subst g
  exact congrArg (fun t => (⟨f, t⟩ : Total C R S)) (Subtype.ext hz)

/-- Coefficient change retains the candidate and both identification matrices. -/
def push (b : S →ₐ[R] U) (x : Total C R S) : Total C R U := by
  letI := x.1.toRingHom.toAlgebra
  letI := (b.comp x.1).toRingHom.toAlgebra
  let g : S →ₐ[A] U := ⟨b.toRingHom, fun _ => rfl⟩
  exact ⟨b.comp x.1, C.mapPoint g x.2⟩


/-- Read the candidate first, then evaluate the relative chart at the same map. -/
def read (q : C.CoordinateRing →ₐ[R] S) : Total C R S := by
  let f := q.comp (IsScalarTower.toAlgHom R A C.CoordinateRing)
  letI := f.toRingHom.toAlgebra
  let g : C.CoordinateRing →ₐ[A] S := ⟨q.toRingHom, fun _ => rfl⟩
  exact ⟨f, C.pointEquiv g⟩

/-- Recover the absolute point by restricting the scalar action on a relative point. -/
def write (x : Total C R S) : C.CoordinateRing →ₐ[R] S := by
  letI := x.1.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom x.1
  exact (C.pointEquiv.symm x.2).restrictScalars R

/-- The chart algebra over the fixed data represents all the coordinates at once. -/
def absolute : (C.CoordinateRing →ₐ[R] S) ≃ Total C R S where
  toFun := read C
  invFun := write C
  left_inv q := by
    let f := q.comp (IsScalarTower.toAlgHom R A C.CoordinateRing)
    letI := f.toRingHom.toAlgebra
    let g : C.CoordinateRing →ₐ[A] S := ⟨q.toRingHom, fun _ => rfl⟩
    exact AlgHom.ext (fun a => AlgHom.congr_fun (C.pointEquiv.symm_apply_apply g) a)
  right_inv x := by
    letI := x.1.toRingHom.toAlgebra
    let g := C.pointEquiv.symm x.2
    apply total_ext C
    · exact AlgHom.ext (fun a => g.commutes a)
    · exact congrArg Subtype.val (C.pointEquiv.apply_symm_apply x.2)

/-- Evaluating the absolute point over a new ring maps all coordinates. -/
theorem absolute_natural (b : S →ₐ[R] U) (q : C.CoordinateRing →ₐ[R] S) :
    absolute C (b.comp q) = push C b (absolute C q) :=
  total_ext C rfl rfl

end SHIGURE.ConditionalLift
