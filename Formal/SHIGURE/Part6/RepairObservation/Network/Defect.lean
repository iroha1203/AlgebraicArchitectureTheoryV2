import Formal.SHIGURE.Part6.RepairObservation.Network.Family

/-! # Generating the coefficients of Construction 21.1

## Implementation notes

All coefficients are returned to the original projection kernels by the
linear equivalence of Theorem 11.13. The supplied shifts are sufficient to
build the input coefficient. The path part of the correction map uses only
the edge matrices.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {x y : V} {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (U : Closed K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))

/-- The coefficient on the entire input kernel, obtained from primitive
edge and face coefficients by the path recursion of (21.2). -/
def coefficient : D.input U →ₗ[k] (selection L (D.ref 0)).C2 K :=
  LinearMap.pi fun f => (line L (D.ref 0) (K.tgt f)).symm.toLinearMap.comp
    ((LinearMap.proj f).comp (D.defectMap.domRestrict (D.input U)))

/-- Read a computed direction in the common state module. -/
theorem coefficient_label (v : D.input U) (f : K.F) :
    label L (D.ref 0) (K.tgt f) (D.coefficient L U v f) = D.defectMap v.val f :=
  (line L (D.ref 0) (K.tgt f)).apply_symm_apply _

/-- The vector read from the vertical automorphism is independent
of both choices of reference. -/
theorem same_label (R S : Edge V → A ≃ᵃ[k] A) (x : V)
    (b : (selection L R).A x) : label L R x b = label L S x b := rfl

/-- Read a defect at any input with the same labels as at the origin. -/
theorem delta_label (v : D.input U) (f : K.F) :
    label L (D.ref 0) (K.tgt f) (((D.family L U align).frame v).delta f) =
      D.delta v.val f :=
  (same_label L (D.ref 0) (D.ref v.val) _ _).trans (D.actual_delta L align v.val f)

/-- Construction 21.1 in the affine tower. The affine dependence of
the native defects is a theorem on the generated family. -/
theorem affine (v : D.input U) :
    ((D.family L U align).frame v).delta =
      ((D.family L U align).frame 0).delta + D.coefficient L U v := by
  funext f
  apply (label L (D.ref 0) (K.tgt f)).injective
  rw [Pi.add_apply, map_add, D.delta_label, D.delta_label, D.coefficient_label]
  change D.delta v.val f = D.delta 0 f + _
  rw [D.delta_zero, D.delta_affine, Pi.add_apply]

/-- All edge corrections evaluated in the original state module. -/
def edgeLabels (v : P) (h : (selection L (D.ref v)).C1) (e : Edge V) : A :=
  label L (D.ref v) e.2.1 (h e)

/-- Products of suffix matrices determine the actual correction on
the path, independent of its reference translation. -/
theorem correction_label (v : P) (h : (selection L (D.ref v)).C1) (w : Path x y) :
    label L (D.ref v) y ((selection L (D.ref v)).T h w) =
      translation D.M w (D.edgeLabels L v h) := by
  induction w with
  | nil => exact map_zero _
  | @cons y z w e ih =>
    rw [Selection.T, map_add, D.edgeRho_label L v ⟨y,z,e⟩, ih, translation_cons]
    rfl

/-- Every component of the actual degree-one differential is the computed
one, including repeated edges in the paths. -/
theorem differential_label (v : P) (h : (selection L (D.ref v)).C1) (f : K.F) :
    label L (D.ref v) (K.tgt f) ((selection L (D.ref v)).d1 K h f) =
      faceMap D.M K (D.edgeLabels L v h) f := by
  rw [Selection.d1_face, map_sub, D.correction_label, D.correction_label, faceMap_apply]

end SHIGURE.Ariadne.Network.Primitives
