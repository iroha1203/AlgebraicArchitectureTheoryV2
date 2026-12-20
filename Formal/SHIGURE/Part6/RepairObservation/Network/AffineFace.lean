import Formal.SHIGURE.Part6.RepairObservation.Network.AffinePath

/-! # Computing face defects in Construction 21.1

## Implementation notes

Use arrays indexed by all named faces, with a later restriction to the
relative space. This keeps the fixed equations available when computing
the input kernel. The law is equality of the actual operations at every
state. Evaluation at one point becomes sufficient only after checking
the equality of the ordered products.
-/

namespace SHIGURE.Ariadne.Network
open Quiver
universe u v w t r s
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] (M : Edge V → A ≃ₗ[R] A) (K : Cells.{w,t,r,s} V)

/-- The two paths in (11.3) use the same array of corrections. -/
def faceMap : (Edge V → A) →ₗ[R] (K.F → A) where
  toFun h f := translation M (K.left f) h - translation M (K.right f) h
  map_add' h k := by
    funext f
    rw [Pi.add_apply, map_add, map_add, add_sub_add_comm]
  map_smul' a h := by
    funext f
    rw [Pi.smul_apply, map_smul, map_smul, smul_sub]
    rfl

/-- Read the row of the face differential at a named face. -/
theorem faceMap_apply (h : Edge V → A) (f : K.F) :
    faceMap M K h f = translation M (K.left f) h - translation M (K.right f) h := rfl

/-- The signed defect in (21.2) before imposing the fixed and three-cell tests. -/
def signedDefect (t : Edge V → A) (c : K.F → A) : K.F → A := c + faceMap M K t

/-- The formula of Construction 21.1 recovers the named face coordinate. -/
theorem signedDefect_apply (t : Edge V → A) (c : K.F → A) (f : K.F) :
    signedDefect M K t c f = c f + translation M (K.left f) t - translation M (K.right f) t :=
  (add_sub_assoc _ _ _).symm

/-- Construction 21.1. State evaluation produces the calculated defect
whenever the two face paths have the specified common linear part. -/
theorem evaluate_defect (t : Edge V → A) (c : K.F → A) (f : K.F)
    (align : linearPart M (K.left f) = linearPart M (K.right f)) (a : A) :
    c f + evaluate M t (K.left f) a =
      signedDefect M K t c f + evaluate M t (K.right f) a := by
  rw [evaluate_eq, evaluate_eq, align, signedDefect_apply, add_left_comm, add_left_comm
    (c f + _ - _), sub_add_cancel]

/-- The vanishing test compares the operations themselves in (21.2). -/
theorem face_law_iff (t : Edge V → A) (c : K.F → A) (f : K.F)
    (align : linearPart M (K.left f) = linearPart M (K.right f)) :
    (∀ a, c f + evaluate M t (K.left f) a = evaluate M t (K.right f) a) ↔
      signedDefect M K t c f = 0 := by
  constructor
  · intro h
    exact add_right_cancel ((evaluate_defect M K t c f align 0).symm.trans
      ((h 0).trans (zero_add _).symm))
  · intro h a
    rw [evaluate_defect M K t c f align, h, zero_add]

/-- The test on an entire presentation does not require any chosen repair. -/
theorem laws_iff (t : Edge V → A) (c : K.F → A)
    (align : ∀ f, linearPart M (K.left f) = linearPart M (K.right f)) :
    (∀ f a, c f + evaluate M t (K.left f) a = evaluate M t (K.right f) a) ↔
      signedDefect M K t c = 0 :=
  (forall_congr' fun f => face_law_iff M K t c f (align f)).trans funext_iff.symm

/-- The effect of postcomposing each actual operation by its translation
is independent of the reference translations, as in Lemma 11.3. -/
theorem signedDefect_add (t : Edge V → A) (c : K.F → A) (h : Edge V → A) :
    signedDefect M K (t + h) c = signedDefect M K t c + faceMap M K h := by
  change c + faceMap M K (t + h) = c + faceMap M K t + faceMap M K h
  rw [map_add, add_assoc]

/-- Matrix-free equation (21.1) for actual affine operations, before the
choice of a scope. This version also works over the integers. -/
theorem corrected_laws_iff (t : Edge V → A) (c : K.F → A) (h : Edge V → A)
    (align : ∀ f, linearPart M (K.left f) = linearPart M (K.right f)) :
    (∀ f a, c f + evaluate M (t + h) (K.left f) a = evaluate M (t + h) (K.right f) a) ↔
      faceMap M K h = -signedDefect M K t c := by
  rw [laws_iff M K _ _ align, signedDefect_add, add_comm, ← eq_neg_iff_add_eq_zero]

variable {P : Type*} [AddCommGroup P] [Module R P]
  (T : P →ₗ[R] (Edge V → A)) (C : P →ₗ[R] (K.F → A))

/-- The input part of the defect computed directly from the edge and face data. -/
def defectLinear : P →ₗ[R] (K.F → A) := C + (faceMap M K).comp T

/-- Construction 21.1. Both edge coefficients and face coefficients
contribute to the actual defect at an arbitrary parameter. -/
theorem signedDefect_affine (t : Edge V → A) (c : K.F → A) (v : P) :
    signedDefect M K (t + T v) (c + C v) = signedDefect M K t c + defectLinear M K T C v := by
  change c + C v + faceMap M K (t + T v) = c + faceMap M K t + (C v + faceMap M K (T v))
  rw [map_add, add_add_add_comm]

variable {R' A' : Type*} [CommRing R'] [AddCommGroup A'] [Module R' A']
  (M' : Edge V → A' ≃ₗ[R'] A') (g : A →+ A')
  (comm : ∀ e a, g (M e a) = M' e (g a))

include comm in
/-- The correction map commutes with coefficient maps intertwining edge transport. -/
theorem map_faceMap (t : Edge V → A) :
    g ∘ faceMap M K t = faceMap M' K (g ∘ t) := by
  funext f
  rw [Function.comp_apply, faceMap_apply, faceMap_apply, map_sub,
    map_translation M M' g comm, map_translation M M' g comm]

include comm in
/-- Specializing edge and comparison translations preserves the signed defect. -/
theorem map_signedDefect (t : Edge V → A) (c : K.F → A) :
    g ∘ signedDefect M K t c = signedDefect M' K (g ∘ t) (g ∘ c) := by
  funext f
  rw [Function.comp_apply, signedDefect_apply, signedDefect_apply, map_sub, map_add,
    map_translation M M' g comm, map_translation M M' g comm]
  rfl

end SHIGURE.Ariadne.Network
