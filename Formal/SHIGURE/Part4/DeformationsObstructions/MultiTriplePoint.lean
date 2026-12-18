import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleValue

/-! # The point over Q₂ and its specified class in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {S : Generators k A ι}
variable [Fintype ι] {u v w : Tangent S}
namespace Corrections
variable (c : Corrections S u v w)

/-- The three equations suffice for a point over Q₂. -/
theorem lower_exists : ∃ y : Based (tripleTop k) A, ∀ i, y.point (S.val i) =
    (tripleTop k).project (c.inputs 0 i) :=
  Based.exists_point S _ _ (fun _ => rfl) (fun x => ⟨_,(c.uncorrected x).symm⟩)

/-- The point retaining all chosen pair corrections. -/
def lower : Based (tripleTop k) A := c.lower_exists.choose

/-- Values of the lower point on generators. -/
theorem lower_apply (i : ι) : c.lower.point (S.val i) =
    (tripleTop k).project (c.inputs 0 i) :=
  c.lower_exists.choose_spec i

/-- The actual element of E, before passing to its class. -/
def residual : Functional S := c.lower.representative S _ c.lower_apply

/-- The residual is the sum of the cubic term and three mixed terms,
as a functional on the conormal module itself. -/
theorem residual_apply (p : S.toExtension.ker) :
    read S c.residual p = c.value p.val := by
  apply (tripleTop k).faithful
  rw [residual,Based.read_representative,c.uncorrected]

/-- The specified class of the point over Q₂ is precisely the
residual class, under the coefficient identification of Theorem 12.2. -/
theorem residual_class : classOf S c.residual = c.lower.specified S :=
  Based.representative_class _ _ _ _

/-- A lift with this particular choice of pair corrections exists
precisely when its class vanishes, as in Theorem 12.16(3). -/
theorem fixed_iff : classOf S c.residual = 0 ↔
    ∃ g : A →ₐ[k] Triple k, (tripleTop k).project.comp g = c.lower.point := by
  rw [c.residual_class,Based.specified_zero]

end Corrections

end SHIGURE.Mixed
