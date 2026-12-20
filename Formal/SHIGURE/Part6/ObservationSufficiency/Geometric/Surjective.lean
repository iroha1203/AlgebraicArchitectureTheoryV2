import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Surjectivity from geometric square roots in Example 20.11

## Implementation notes

Lift a given scheme point to the algebraic closure of its residue field.
A square root exists on this geometric test scheme. Evaluation of the
lifted morphism at its closed point gives a point of the actual source
lying above the original point, including nonclosed points.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- Every geometric point lifts. The two signs need not yet be distinct. -/
theorem geometric_lift {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ torus k) : Nonempty (Fiber x (square k)) :=
  (lift_iff k (Spec.preimage x).hom x (Spec.map_preimage x)).mpr
    (IsAlgClosed.exists_pow_nat_eq _ zero_lt_two)

/-- The image of any field-valued point lifts as a point, even when the
field itself does not contain a square root. -/
theorem lift_image {K : Type u} [Field K] (x : Spec (.of K) ⟶ torus k) :
    ∃ y : torus k, square k y = x (IsLocalRing.closedPoint K) := by
  let i := Spec.map (ofHom (algebraMap K (AlgebraicClosure K)))
  obtain ⟨y⟩ := geometric_lift k (i ≫ x)
  let s := IsLocalRing.closedPoint (AlgebraicClosure K)
  refine ⟨y.val s, ?_⟩
  rw [← Scheme.Hom.comp_apply, y.property, Scheme.Hom.comp_apply]
  exact congrArg x (Subsingleton.elim _ _)

/-- Example 20.11 on all points of the target, by passage to a geometric
point and evaluation of the actual square-root morphism. -/
theorem surjective : Surjective (square k) := by
  constructor
  intro p
  obtain ⟨y,hy⟩ := lift_image k ((torus k).fromSpecResidueField p)
  exact ⟨y, hy.trans (Scheme.fromSpecResidueField_apply _ _)⟩

end SHIGURE.Query.Geometric
