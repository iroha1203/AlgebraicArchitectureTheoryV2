import Formal.SHIGURE.Part4.Ariadne.ParameterBlockMatrix
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockCriterion
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockTarget
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockDiff

/-! # The actual local system at every admissible value in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

variable (D : Layout K) (U : Closed K) (O : Set (Edge V))
variable (p : locus M d K c D.P)

/-- The unused case of the constant matrix cannot occur at a
point of the locus, even if the ambient origin is excluded. -/
theorem faceMap_eq : faceMap M d K D U = Space.d1 (R := selection L (ref M d p.val)) k (scalar L (ref M d p.val)) D.P U := by
  classical
  unfold faceMap
  rw [if_pos (aligned M d K c D.P p)]
  exact d1_eq L M d p.val D U

/-- The actual local system results from changing the right hand
side alone. No agreement of local or global solutions is assumed. -/
theorem matrix_eq :
    Symbolic.atValue (matrix M d K D U O (rhs M d K c D U 0)) (rhs M d K c D U).linear p.val =
      Blocks.actual (R := selection L (ref M d p.val)) k (scalar L (ref M d p.val)) D O U
        (realize L M d K c D.P p) (realize_laws L M d K c D.P p).2 :=
  local_eq k (scalar L (ref M d p.val)) D O U (realize L M d K c D.P p)
    (realize_laws L M d K c D.P p).2 p.val (Partition.split k D O U (anchor M d))
    (faceMap M d K D U) (Space.d0 k (scalar (fun _ => 1) (ref M d 0)) D.P U)
    (rhs M d K c D U) (chain M d K D U)
    (split_eq L M d p.val K D U O) (faceMap_eq L M d K c D U p)
    (d0_eq L M d p.val D U) (rhs_eq L M d K c D U p)

end SHIGURE.Ariadne.AffineFamily
