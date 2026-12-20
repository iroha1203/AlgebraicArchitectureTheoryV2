import Formal.SHIGURE.Part6.RepairObservation.Network.AffinePath

/-! # Pasting the comparisons in (21.2)

## Implementation notes

Transport the comparison vector through the suffix of each oriented step.
The edge translations cancel in the conjugation. Using the face comparison
vectors directly retains the actual three-cell test even before imposing
the equations on the fixed part. The field case is compared with the
pasting of Setting 11.1 in the affine tower.
-/

namespace SHIGURE.Ariadne.Network
open Quiver
universe u v w t r s
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {x y : V} (M : Edge V → A ≃ₗ[R] A)
  (K : Cells.{w,t,r,s} V) {a b : Path x y}

/-- Formula (11.1) for the affine maps in (21.2), with an arbitrary suffix. -/
theorem evaluate_shift (t : Edge V → A) (w : Path x y) (c z : A) :
    evaluate M t w (c + z) = linearPart M w c + evaluate M t w z := by
  rw [evaluate_eq, evaluate_eq, map_add, add_assoc]

/-- The two orientations of a face use inverse translations in (21.2). -/
def stepValue (c : K.F → A) : Step K.toFaces a b → A
  | .positive f _ w => linearPart M w (c f)
  | .negative f _ w => -linearPart M w (c f)

/-- A script records the actual composition order of its comparisons. -/
def scriptValue (c : K.F → A) {a : Path x y} :
    ∀ {b : Path x y}, Script K.toFaces a b → A
  | _, @Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    stepValue M K c e + scriptValue c l

/-- Pasting appends the new comparison on the left. -/
theorem scriptValue_cons {d : Path x y} (c : K.F → A) (l : Script K.toFaces a b)
    (e : Step K.toFaces b d) :
    scriptValue M K c (@Path.cons _ (K.toFaces.steps x y) a b d l e) = stepValue M K c e + scriptValue M K c l := rfl

/-- The signed sum of translations is linear in all the specified comparisons. -/
def scriptMap (l : Script K.toFaces a b) : (K.F → A) →ₗ[R] A where
  toFun c := scriptValue M K c l
  map_add' c d := by
    induction l with
    | nil => exact (zero_add 0).symm
    | cons l e ih =>
      have h : stepValue M K (c + d) e = stepValue M K c e + stepValue M K d e := by
        cases e with
        | positive f _ w => exact map_add _ _ _
        | negative f _ w =>
          rw [stepValue, stepValue, stepValue, Pi.add_apply, map_add, neg_add]
      rw [scriptValue_cons, scriptValue_cons, scriptValue_cons, h, ih, add_add_add_comm]
  map_smul' r c := by
    induction l with
    | nil => exact (smul_zero _).symm
    | cons l e ih =>
      have h : stepValue M K (r • c) e = r • stepValue M K c e := by
        cases e with
        | positive f _ w => exact map_smul (linearPart M w) r (c f)
        | negative f _ w =>
          rw [stepValue, stepValue, Pi.smul_apply, map_smul, smul_neg]
      rw [scriptValue_cons, scriptValue_cons, h, ih, smul_add]
      rfl

/-- Script evaluation is the value of the corresponding linear map. -/
theorem scriptMap_apply (l : Script K.toFaces a b) (c : K.F → A) :
    scriptMap M K l c = scriptValue M K c l := rfl

/-- The three-cell equations compare both scripts with the same endpoints. -/
def tripleMap : (K.F → A) →ₗ[R] (K.G → A) where
  toFun c g := scriptMap M K (K.upper g) c - scriptMap M K (K.lower g) c
  map_add' c d := by
    funext g
    rw [Pi.add_apply, map_add, map_add, add_sub_add_comm]
  map_smul' r c := by
    funext g
    rw [Pi.smul_apply, map_smul, map_smul, smul_sub]
    rfl

/-- Read one three-cell entry of the map used for the input kernel. -/
theorem tripleMap_apply (c : K.F → A) (g : K.G) :
    tripleMap M K c g = scriptValue M K c (K.upper g) - scriptValue M K c (K.lower g) :=
  rfl

/-- Equality of all pasted translations can be checked at zero. -/
theorem tripleMap_eq_zero_iff (c : K.F → A) :
    tripleMap M K c = 0 ↔
      ∀ g z, scriptValue M K c (K.upper g) + z = scriptValue M K c (K.lower g) + z := by
  constructor
  · intro h g z
    exact congrArg (· + z) (sub_eq_zero.mp (congrFun h g))
  · intro h
    funext g
    exact sub_eq_zero.mpr (add_right_cancel (h g 0))

variable {R' A' : Type*} [CommRing R'] [AddCommGroup A'] [Module R' A']
  (M' : Edge V → A' ≃ₗ[R'] A') (g : A →+ A')
  (comm : ∀ e a, g (M e a) = M' e (g a))

include comm in
/-- Comparison sums use only addition and the specified linear transport,
so passage to new coefficients preserves their values. -/
theorem map_scriptValue (c : K.F → A) (l : Script K.toFaces a b) :
    g (scriptValue M K c l) = scriptValue M' K (g ∘ c) l := by
  induction l with
  | nil => exact map_zero _
  | cons l e ih =>
    rw [scriptValue_cons, scriptValue_cons, map_add, ih]
    congr 1
    cases e with
    | positive f _ w => exact map_linearPart M M' g comm w (c f)
    | negative f _ w =>
      rw [stepValue, stepValue, map_neg, map_linearPart M M' g comm]
      rfl

include comm in
/-- Specialization commutes with the homogeneous three-cell tests. -/
theorem map_tripleMap (c : K.F → A) :
    g ∘ tripleMap M K c = tripleMap M' K (g ∘ c) := by
  funext f
  rw [Function.comp_apply, tripleMap_apply, tripleMap_apply, map_sub,
    map_scriptValue M K M' g comm, map_scriptValue M K M' g comm]

end SHIGURE.Ariadne.Network
