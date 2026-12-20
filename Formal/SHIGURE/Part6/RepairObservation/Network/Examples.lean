import Formal.SHIGURE.Part6.RepairObservation.Network.Probes
import Mathlib.LinearAlgebra.Prod

/-! # Independent fixed-face and three-cell tests in Construction 21.1

## Implementation notes

A single loop moves with the first parameter. One face compares it
with the empty path. A second face from the empty path to itself is
used once in the upper script of a three-cell. This gives independent
tests of the second and third coordinates while allowing variation
of an actual fixed operation.
-/

namespace SHIGURE.Ariadne.Network.Tests
open Quiver

/-- One vertex with exactly one named loop for the moving fixed operation. -/
def quiver : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩

attribute [local instance] quiver

/-- The two faces have different left paths and the same right path. -/
def faces : Faces.{0,0,0} Unit where
  F := Bool
  src _ := ()
  tgt _ := ()
  left
    | false => Path.nil.cons ()
    | true => Path.nil
  right _ := Path.nil

/-- One comparison is pasted against the identity comparison. -/
def cells : Cells.{0,0,0,0} Unit where
  toFaces := faces
  G := Unit
  start _ := ()
  finish _ := ()
  initial _ := Path.nil
  final _ := Path.nil
  upper _ :=
    letI := faces.steps () ()
    let e : (Path.nil : Path () ()) ⟶ (Path.nil : Path () ()) :=
      Step.positive (D := faces) true .nil .nil
    Path.nil.cons e
  lower _ := @Path.nil _ (faces.steps () ()) Path.nil

/-- Fix the loop and the first face, leaving the three-cell test independent. -/
def fixed : Closed cells where
  vertices := Set.univ
  edges := Set.univ
  faces := {false}
  triples := ∅
  edge _ _ := ⟨trivial, trivial⟩
  face f hf := by
    have h : f = false := hf
    subst f
    exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  triple _ h := False.elim h

variable (R : Type*) [CommRing R]

/-- A fixed edge changes by `x`, its comparison by `y - x`, and the
second comparison by `z`. Thus fixing the edge is relative to the input. -/
def data : Primitives R (R × R × R) R cells where
  M _ := LinearEquiv.refl R R
  t₀ := 0
  T := LinearMap.pi fun _ => LinearMap.fst R R (R × R)
  c₀ := 0
  C := LinearMap.pi fun (f : Bool) =>
    if f then (LinearMap.snd R R R).comp (LinearMap.snd R R (R × R))
    else (LinearMap.fst R R R).comp (LinearMap.snd R R (R × R)) - LinearMap.fst R R (R × R)

/-- Both paths on each face have equal linear parts. -/
theorem aligned (f : cells.F) :
    linearPart (data R).M (cells.left f) = linearPart (data R).M (cells.right f) := by
  cases f <;> rfl

/-- The fixed face detects the second coordinate even with a moving edge. -/
theorem fixed_value (v : R × R × R) : (data R).delta v false = v.2.1 := by
  change 0 + (v.2.1 - v.1) + (0 + (0 + v.1) - 0) = v.2.1
  rw [zero_add, zero_add, zero_add, sub_zero, sub_add_cancel]

/-- The upper script alone contributes the third coordinate. -/
theorem pasted_value (v : R × R × R) :
    tripleMap (data R).M cells ((data R).comparisons v) () = v.2.2 := by
  change 0 + v.2.2 + 0 - 0 = v.2.2
  rw [zero_add, add_zero, sub_zero]

/-- The exact common kernel accepts the first direction and rejects both
kinds of inadmissible parameter, for independent reasons. -/
theorem input_iff (v : R × R × R) :
    v ∈ (data R).input fixed ↔ v.2.1 = 0 ∧ v.2.2 = 0 := by
  have hf : ∀ f ∈ fixed.faces, (data R).delta 0 f = 0 := by
    intro f h
    have eq : f = false := h
    rw [eq, fixed_value]
    rfl
  have hp : tripleMap (data R).M cells (data R).c₀ = 0 := map_zero _
  rw [(data R).mem_input_iff fixed hf hp]
  constructor
  · rintro ⟨h, g⟩
    exact ⟨(fixed_value R v).symm.trans (h false rfl),
      (pasted_value R v).symm.trans (congrFun g ())⟩
  · rintro ⟨h, g⟩
    refine ⟨?_, funext fun _ => (pasted_value R v).trans g⟩
    intro f hf
    have eq : f = false := hf
    rw [eq, fixed_value, h]

/-- Every shift of the fixed operation occurs at a valid input. -/
theorem moving_fixed (x : R) :
    (x, 0, 0) ∈ (data R).input fixed ∧
      (data R).edge (x, 0, 0) ⟨(), (), ()⟩ 0 = x := by
  refine ⟨(input_iff R _).mpr ⟨rfl, rfl⟩, ?_⟩
  change 0 + (0 + x) = x
  rw [zero_add, zero_add]

variable [Nontrivial R]

/-- Changing just the fixed-face defect fails the first kernel condition. -/
theorem fails_fixed : ((0, 1, 0) : R × R × R) ∉ (data R).input fixed :=
  fun h => one_ne_zero ((input_iff R _).mp h).1

/-- Changing just the three-cell equality fails the second kernel condition. -/
theorem fails_pasting : ((0, 0, 1) : R × R × R) ∉ (data R).input fixed :=
  fun h => one_ne_zero ((input_iff R _).mp h).2

end SHIGURE.Ariadne.Network.Tests
