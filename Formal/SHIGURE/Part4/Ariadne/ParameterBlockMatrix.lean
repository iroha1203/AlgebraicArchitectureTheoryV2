import Formal.SHIGURE.Part4.Ariadne.ParameterBlockData

/-! # Local coefficient matrices before evaluation in Theorem 11.11

## Implementation notes

Choosing a valid frame to obtain a chain condition would require an
admissible point before the symbolic plan could be formed. Only core
agreement is needed for this condition. In its absence there is no
admissible evaluation, so use the zero face map to keep the plan
defined without asserting a chain identity for inconsistent paths.
-/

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

/-- If the constant core test fails the locus is already empty.
Use zero as the unused face matrix in this case, so that even an
inconsistent input gives a total construction of a chain complex. -/
def faceMap : Space.C1 k D.P U (anchor M d) →ₗ[k] Space.C2 k D.P U (anchor M d) := by
  classical
  exact if ∀ f, core M (K.left f) = core M (K.right f) then
    Space.d1 k (scalar (fun _ => 1) (ref M d 0)) D.P U else 0

/-- Chain condition from the actual reference paths. In the matching
case use the ambient origin with zero face translations. The frame
need not obey the fixed laws or three-cell equations. -/
theorem chain (a : Space.C0 k D.P U (anchor M d)) :
    faceMap M d K D U (Space.d0 k (scalar (fun _ => 1) (ref M d 0)) D.P U a) = 0 := by
  classical
  unfold faceMap
  split
  · rename_i h
    exact Space.d1_d0 k (scalar (fun _ => 1) (ref M d 0)) D.P U
      (actual (fun _ => 1) M d 0 K (fun _ => 0) h) a
  · rfl

/-- Build the four constant maps, retaining a free constant term. -/
def matrix (b : Space.C2 k D.P U (anchor M d)) :
    Blocks.System k (Partition.Private k D O U (anchor M d)) (Partition.Public k D O U (anchor M d))
      (Space.C2 k D.P U (anchor M d)) (Space.C0 k D.P U (anchor M d)) :=
  Blocks.ofSplit (Partition.split k D O U (anchor M d)) (faceMap M d K D U)
    (Space.d0 k (scalar (fun _ => 1) (ref M d 0)) D.P U) b (chain M d K D U)

end SHIGURE.Ariadne.AffineFamily
