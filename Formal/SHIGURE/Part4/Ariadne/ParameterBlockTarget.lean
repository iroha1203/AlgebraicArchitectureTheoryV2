import Formal.SHIGURE.Part4.Ariadne.ParameterBlockData

/-! # The symbolic right hand side of Theorem 11.11

## Implementation notes

Requiring the fixed equations on the ambient space would rule out
families where only some parameters obey them. Projecting away the
fixed rows gives an affine map into the relative space everywhere.
The original equations are still tested on the locus, so this
projection does not alter any admissible right hand side.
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

variable (D : Layout K) (U : Closed K)

/-- Insert the face vectors into the actual target kernels, clearing the
fixed coordinates even for parameters outside the admissible locus. -/
def relativeFaces : (U.faces → A) →ₗ[k] Space.C2 k D.P U (anchor M d) := by
  classical
  let read : U.faces → ((U.faces → A) →ₗ[k] A) := fun f =>
    if f.val ∈ D.P.faces then 0 else LinearMap.proj f
  let rows : ∀ f : U.faces, (U.faces → A) →ₗ[k] (anchor M d).A (K.tgt f.val) :=
    fun f => (line (fun _ => 1) (ref M d 0) (K.tgt f.val)).symm.toLinearMap.comp (read f)
  refine (LinearMap.pi rows).codRestrict (Space.C2 k D.P U (anchor M d)) fun a => ?_
  refine (Piece.mem_relative (U := U.faces) (fun f : K.F => (anchor M d).A (K.tgt f))
    D.P.faces _).mpr fun f hf => ?_
  change (line (fun _ => 1) (ref M d 0) (K.tgt f.val)).symm (read f a) = 0
  have h : read f = 0 := if_pos hf
  rw [h, LinearMap.zero_apply, map_zero]

/-- The negative relative defect on the whole parameter space. -/
def rhs : P →ᵃ[k] Space.C2 k D.P U (anchor M d) :=
  -((relativeFaces M d K D U).toAffineMap.comp (fixedTest M d K c U))

/-- At every admissible parameter the fixed coordinates already vanish.
The symbolic expression gives the signed defect of the realized frame. -/
theorem rhs_eq (p : locus M d K c D.P) :
    rhs M d K c D U p.val = Space.target k D.P U (realize L M d K c D.P p)
      (realize_laws L M d K c D.P p).2 := by
  classical
  apply Subtype.ext
  funext f
  let read : (U.faces → A) →ₗ[k] A :=
    if f.val ∈ D.P.faces then 0 else LinearMap.proj f
  let e := line (fun _ => 1) (ref M d 0) (K.tgt f.val)
  change -(e.symm (read (fixedTest M d K c U p.val))) =
    -((realize L M d K c D.P p).delta f.val)
  apply congrArg Neg.neg
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (defect_eq L M d p.val K c (aligned M d K c D.P p) f.val).symm
  by_cases hf : f.val ∈ D.P.faces
  · have h : read = 0 := if_pos hf
    rw [h, LinearMap.zero_apply]
    exact ((fixed_iff L M d p.val K c (aligned M d K c D.P p) D.P).mp
      (realize_laws L M d K c D.P p).2 f.val hf).symm
  · have h : read = LinearMap.proj f := if_neg hf
    rw [h]
    rfl

end SHIGURE.Ariadne.AffineFamily
