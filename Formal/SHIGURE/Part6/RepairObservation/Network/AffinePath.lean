import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi

/-! # Affine operations along typed paths in Construction 21.1

## Implementation notes

Evaluate the actual operations on a state before taking their value at zero.
The resulting linear map has all edge translations as its domain, so repeated
occurrences use the same input and each occurrence contributes separately.
Working over a commutative ring also gives the maps used by (21.18).
Lists of vertices would forget the names of parallel edges.
-/

namespace SHIGURE.Ariadne.Network
open Quiver
universe u v w t
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {x y z : V} (M : Edge V → A ≃ₗ[R] A)

/-- In (21.2), each final edge acts on the state delivered by the previous path. -/
def evaluate (t : Edge V → A) {x : V} : ∀ {y : V}, Path x y → A → A
  | _, .nil => id
  | _, @Path.cons _ _ _ y z w e =>
    fun a => M ⟨y, z, e⟩ (evaluate t w a) + t ⟨y, z, e⟩

/-- API for (21.2). The empty path retains the initial state. -/
theorem evaluate_nil (t : Edge V → A) (x : V) (a : A) :
    evaluate M t (Path.nil : Path x x) a = a := rfl

/-- API for (21.2). The state update uses the specified named edge. -/
theorem evaluate_cons (t : Edge V → A) (w : Path x y) (e : y ⟶ z) (a : A) :
    evaluate M t (w.cons e) a = M ⟨y, z, e⟩ (evaluate M t w a) + t ⟨y, z, e⟩ := rfl

/-- A path followed by a second path evaluates in travel order. -/
theorem evaluate_comp (t : Edge V → A) (w : Path x y) (p : Path y z) (a : A) :
    evaluate M t (w.comp p) a = evaluate M t p (evaluate M t w a) := by
  induction p with
  | nil => rfl
  | cons p e ih => rw [Path.comp_cons, evaluate_cons, evaluate_cons, ih]

/-- Path transport in (21.2) is the ordered product of the linear parts. -/
def linearPart {x : V} : ∀ {y : V}, Path x y → A ≃ₗ[R] A
  | _, .nil => LinearEquiv.refl R A
  | _, @Path.cons _ _ _ y z w e => (linearPart w).trans (M ⟨y, z, e⟩)

/-- The empty product of edge transports acts identically. -/
theorem linearPart_nil (x : V) :
    linearPart M (Path.nil : Path x x) = LinearEquiv.refl R A := rfl

/-- API for the ordered product in Construction 21.1. -/
theorem linearPart_cons (w : Path x y) (e : y ⟶ z) (a : A) :
    linearPart M (w.cons e) a = M ⟨y, z, e⟩ (linearPart M w a) := rfl

/-- Construction 21.1. The state at zero depends linearly on the whole
array of primitive translations, before imposing any face conditions. -/
def translation (w : Path x y) : (Edge V → A) →ₗ[R] A where
  toFun t := evaluate M t w 0
  map_add' t u := by
    induction w with
    | nil => exact (zero_add 0).symm
    | cons w e ih =>
      rw [evaluate_cons, evaluate_cons, evaluate_cons, ih, map_add, Pi.add_apply,
        add_add_add_comm]
  map_smul' r t := by
    induction w with
    | nil => exact (smul_zero _).symm
    | cons w e ih =>
      rw [evaluate_cons, evaluate_cons, ih, map_smul, Pi.smul_apply, smul_add]
      rfl

/-- The translation is recovered from the actual evaluation at zero. -/
theorem translation_apply (w : Path x y) (t : Edge V → A) :
    translation M w t = evaluate M t w 0 := rfl

/-- The empty path contributes no translation in (21.2). -/
theorem translation_nil (x : V) (t : Edge V → A) :
    translation M (Path.nil : Path x x) t = 0 := rfl

/-- Construction 21.1. The recurrence holds for every array of translations. -/
theorem translation_cons (w : Path x y) (e : y ⟶ z) (t : Edge V → A) :
    translation M (w.cons e) t = M ⟨y, z, e⟩ (translation M w t) + t ⟨y, z, e⟩ := rfl

/-- Actual evaluation at any point is the transported state plus the drift. -/
theorem evaluate_eq (t : Edge V → A) (w : Path x y) (a : A) :
    evaluate M t w a = linearPart M w a + translation M w t := by
  induction w with
  | nil => exact (add_zero a).symm
  | cons w e ih =>
    rw [evaluate_cons, ih, map_add, linearPart_cons, translation_cons, add_assoc]

/-- Construction 21.1 and (11.3). Only the linear part of the suffix acts
on the translation of a prefix. -/
theorem translation_comp (w : Path x y) (p : Path y z) (t : Edge V → A) :
    translation M (w.comp p) t = linearPart M p (translation M w t) + translation M p t := by
  rw [translation_apply, evaluate_comp, evaluate_eq M t p]
  rfl

/-- Construction 21.1. Substitute the primitive parameter coefficients
in the path recurrence, keeping all input dimensions. -/
theorem translation_affine {P : Type*} [AddCommGroup P] [Module R P]
    (w : Path x y) (t : Edge V → A) (T : P →ₗ[R] (Edge V → A)) (v : P) :
    translation M w (t + T v) =
      translation M w t + ((translation M w).comp T) v :=
  map_add _ _ _

variable {R' A' : Type*} [CommRing R'] [AddCommGroup A'] [Module R' A']
  (M' : Edge V → A' ≃ₗ[R'] A') (g : A →+ A')
  (comm : ∀ e a, g (M e a) = M' e (g a))

include comm in
/-- A change of coefficients preserving the input linear parts commutes
with evaluating (21.2). Additivity suffices even for different base rings. -/
theorem map_evaluate (t : Edge V → A) (w : Path x y) (a : A) :
    g (evaluate M t w a) = evaluate M' (g ∘ t) w (g a) := by
  induction w with
  | nil => rfl
  | cons w e ih => rw [evaluate_cons, evaluate_cons, map_add, comm, ih]; rfl

include comm in
/-- Input transport of (21.2) commutes with passage to the translation part. -/
theorem map_translation (w : Path x y) (t : Edge V → A) :
    g (translation M w t) = translation M' w (g ∘ t) := by
  rw [translation_apply, map_evaluate M M' g comm, map_zero, translation_apply]

include comm in
/-- Commutation on the generators propagates to their ordered products. -/
theorem map_linearPart (w : Path x y) (a : A) :
    g (linearPart M w a) = linearPart M' w (g a) := by
  induction w with
  | nil => rfl
  | cons w e ih => rw [linearPart_cons, linearPart_cons, comm, ih]

end SHIGURE.Ariadne.Network
