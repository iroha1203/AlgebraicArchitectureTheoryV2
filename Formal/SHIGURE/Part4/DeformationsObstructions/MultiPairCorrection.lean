import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBilinear

/-! # The corrected pair equation of Theorem 12.16(1) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v : Tangent S)

/-- The pair-correction equation in E evaluated on a single relation. -/
theorem pair_correction (w : Ambient ι k) (x : S.toExtension.ker) :
    read S (jacobian S w + binary S u v) x =
      (terms (center S) x.val).pair u.val v.val w := by
  change read S (jacobian S w) x + read S (binary S u v) x = _
  rw [jacobian_apply,binary_apply]
  rfl

/-- Exactly the mixed term remains after fixing the scalar point and
both tangents. This evaluates actual relations before taking any quotient. -/
theorem pair_value (w : Ambient ι k) (x : S.toExtension.ker) :
    aeval (pairAt (center S) u.val v.val w) x.val =
      (pairTop k).line (read S (jacobian S w + binary S u v) x) := by
  rw [(expands (center S) x.val).two,center_zero,tangent_zero,tangent_zero,pair_correction]
  rfl

/-- Testing the corrected coordinates against all relations is equivalent
to the single equation in the conormal dual. -/
theorem pair_point_iff (w : Ambient ι k) :
    (∃ f : A →ₐ[k] Pair k, ∀ i, f (S.val i) = pairAt (center S) u.val v.val w i) ↔
      jacobian S w + binary S u v = 0 := by
  rw [point_iff]
  constructor
  · intro h
    apply read_ext
    intro x
    apply (pairTop k).faithful
    rw [← pair_value,h]
    exact (map_zero (pairTop k).line).symm
  · intro h x
    rw [pair_value,h]
    exact map_zero (pairTop k).line

end SHIGURE.Mixed
