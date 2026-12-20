import Formal.SHIGURE.Part6.RepairObservation.Network.Defect
import Formal.SHIGURE.Part6.RepairObservation.Network.Equation

/-! # The two presentations of the affine equation in (21.1)

## Implementation notes

The signed defect and the correction have values in the relative
submodule of the actual projection kernels. Use the label isomorphisms
on each face to compare their equality with the generated equation
in the original state module. This works in arbitrary dimension.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {x y : V} {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (B : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ B.P.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)
  (S : Set B.Candidate) (v : D.input B.P)
open CategoryTheory Freeze

local notation "𝓕" => D.family L B.P align
local notation "𝓒" => D.coefficient L B.P
local notation "hρ" => D.lin L B.P align
local notation "h₀" => D.family_fixed L B.P align fixed pasted
local notation "hδ" => D.affine L B.P align

/-- In the original coordinates, the right hand side is the computed
affine expression of the primitive network. -/
theorem rhs_label (f : K.F) :
    label L (D.ref 0) (K.tgt f) (((𝓕).rhs B k 𝓒 h₀ hδ v).val f) =
      (-D.delta 0 + (-D.defectMap) v.val) f := by
  rw [(𝓕).rhs_val, Pi.neg_apply, map_neg, D.delta_label]
  change (-D.delta v.val) f = _
  rw [D.delta_zero, D.delta_affine, neg_add, LinearMap.neg_apply]

/-- Every face in the scoped correction map has the two path contributions
generated from its primitive matrices. -/
theorem edgeD_label (h : edges B (R := (𝓕).op 0) k S) (f : K.F) :
    label L (D.ref 0) (K.tgt f) ((edgeD B k hρ S h).val f) =
      faceMap D.M K (D.edgeLabels L 0 h.val) f :=
  D.differential_label L 0 h.val f

/-- The linear equation in actual kernels agrees exactly with the
equation generated from matrices and translations of the network. -/
theorem generated_equation_iff (h : edges B (R := (𝓕).op 0) k S) :
    edgeD B k hρ S h = (𝓕).rhs B k 𝓒 h₀ hδ v ↔
      faceMap D.M K (D.edgeLabels L 0 h.val) = -D.delta 0 + (-D.defectMap) v.val := by
  rw [Subtype.ext_iff, funext_iff, funext_iff]
  refine forall_congr' fun f => ?_
  rw [← D.edgeD_label L B align S h f, ← D.rhs_label L B align fixed pasted v f]
  exact (label L (D.ref 0) (K.tgt f)).injective.eq_iff.symm

end SHIGURE.Ariadne.Network.Primitives
