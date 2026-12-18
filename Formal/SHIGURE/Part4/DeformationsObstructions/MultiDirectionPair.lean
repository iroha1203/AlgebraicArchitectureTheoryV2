import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLower

/-! # The common two-direction point of Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber

/-- Evaluate the two-direction point intrinsically, ignoring only the
mixed coordinate killed by the lower quotient. -/
theorem binary_at (u v : Tangent S) (x : A) :
    (binaryPoint S u v).point x =
      (pairTop k).project (pack₂ (algebraMap A k x)
        (direction S u x).snd (direction S v x).snd 0) := by
  obtain ⟨p,rfl⟩ := S.aeval_val_surjective x
  let g := pairAt (center S) u.val v.val 0
  have he : (binaryPoint S u v).point.comp (aeval S.val) =
      (pairTop k).project.comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X,binary_point]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,center_eval,direction_eval,direction_eval]
  dsimp only [g]
  rw [read_pair,lower_pair]
  exact ⟨rfl,rfl,rfl⟩

/-- The algebra map on the first-order quotient agrees across any two
presentations with the same pair of tangent directions. -/
theorem binary_same {κ : Type u} [Fintype κ] (U : Generators k A κ)
    (u v : Tangent S) (a b : Tangent U)
    (h : direction S u = direction U a) (j : direction S v = direction U b) :
    (binaryPoint S u v).point = (binaryPoint U a b).point := by
  apply AlgHom.ext
  intro x
  rw [binary_at,binary_at,h,j]

end SHIGURE.Mixed
