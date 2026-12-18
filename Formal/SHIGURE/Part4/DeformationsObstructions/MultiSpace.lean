import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePolynomial
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual

/-! # The spaces of Setting 12.15 at a point of the coordinate ring

## Implementation notes

The A-algebra structure on k and the scalar tower encode the given
k-point. All A-actions on the coefficient spaces factor through this
point. Using A-linear maps retains the differential of Lemma C.1 for
presentation comparisons, while restriction gives ordinary k-linearity.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)

/-- The coordinates of the point on the chosen generators. -/
def center : ι → k := fun i => algebraMap A k (S.val i)

/-- The ambient space V of Setting 12.15. -/
abbrev Ambient (ι k : Type u) := ι → k

/-- The space E is dual to the actual conormal module of Lemma C.1. -/
abbrev Functional := S.toExtension.Cotangent →ₗ[A] k

/-- A vector specifies the functional on the differentials of the generators. -/
def frame : Ambient ι k ≃ₗ[A] (S.toExtension.CotangentSpace →ₗ[A] k) :=
  S.cotangentSpaceBasis.constr A

/-- J in the coordinates of the chosen polynomial presentation. -/
def jacobian : Ambient ι k →ₗ[A] Functional S :=
  (Conormal.dual S.toExtension k).comp (frame S).toLinearMap

omit [IsScalarTower k A k] in
/-- In the coordinate frame the Jacobian is the dual conormal differential. -/
theorem jacobian_eq : jacobian S =
    (Conormal.dual S.toExtension k).comp (frame S).toLinearMap := rfl

/-- T consists of the directions which annihilate every relation to first order. -/
abbrev Tangent := LinearMap.ker (jacobian S)

/-- The cokernel O, formed on the actual dual of the relation module. -/
abbrev Obstruction := Functional S ⧸ LinearMap.range (jacobian S)

end SHIGURE.Mixed
