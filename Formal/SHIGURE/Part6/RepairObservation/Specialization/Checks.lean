import Formal.SHIGURE.Part6.RepairObservation.Specialization.Example

/-! # Primitive conditions and concrete outputs at a specialization

## Implementation notes

Test the predicates of Setting 21.11 before and after imposing any
rank conditions. On a loop compared with the empty path, changing a
single sign breaks alignment without affecting invertibility. In
Example 21.14 the zero parameter makes the actual outputs for zero
and one incompatible on one observation fiber.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open Regular Matrix Quiver

namespace Sign

/-- A single face compares one traversal with the identity. -/
def testCells : Cells.{0,0,0,0} Unit where
  F := Unit
  src _ := ()
  tgt _ := ()
  left _ := (Path.nil.cons true : Path () ())
  right _ := Path.nil
  G := Empty
  start := Empty.elim
  finish := Empty.elim
  initial g := nomatch g
  final g := nomatch g
  upper g := nomatch g
  lower g := nomatch g

/-- No fixed faces and no optional edges. -/
def scope : Layout testCells where
  P := {
    vertices := Set.univ
    edges := ∅
    faces := ∅
    triples := ∅
    edge _ h := False.elim h
    face _ h := False.elim h
    triple _ h := False.elim h }
  candidates := ∅
  outside _ h := False.elim h

/-- Both signs are invertible. The one known coordinate must be zero. -/
def system (neg : Bool) : Data ℚ Unit Unit Unit Empty testCells where
  forward _ := if neg then -1 else 1
  backward _ := if neg then -1 else 1
  left _ := by cases neg <;> simp
  right _ := by cases neg <;> simp
  t₀ := 0
  T := 0
  c₀ := 0
  C := 0
  known := 1
  value := 0
  probe := Empty.elim

/-- Evaluate the supplied transport on an actual state. -/
theorem transport (neg : Bool) (x : Unit → ℚ) :
    (system neg).network.M movable x = if neg then -x else x := by
  rw [Data.forward_apply]
  cases neg <;> simp [system, Matrix.neg_mulVec]

/-- With the same aligned family only zero meets the information constraint. -/
theorem valid_pair :
    (system false).Valid scope 0 ∧ ¬ (system false).Valid scope 1 := by
  refine ⟨⟨mulVec_zero _, fun _ h => False.elim h, funext fun g => (g : Empty).elim⟩, ?_⟩
  intro h
  have eq : (1 : Matrix Unit Unit ℚ) *ᵥ (1 : Unit → ℚ) = 0 := h.1
  rw [one_mulVec] at eq
  exact one_ne_zero (congrFun eq ())

/-- The negative action disagrees with the empty path on input one. -/
theorem aligned_pair : (system false).Aligned ∧ ¬ (system true).Aligned := by
  constructor
  · intro f
    ext x i
    exact congrFun (transport false x) i
  · intro h
    have eq : (system true).network.M movable (1 : Unit → ℚ) = 1 :=
      DFunLike.congr_fun (h ()) 1
    rw [transport, if_pos rfl] at eq
    have bad : -(1 : ℚ) = 1 := congrFun eq ()
    norm_num at bad

end Sign

/-- At the origin, zero admits the concrete correction zero but one
requires the failure symbol. The same Boolean cannot decide both. -/
theorem output_pair (k : Type*) [Field k] :
    let φ := algebraMap (Base k) (origin k).asIdeal.ResidueField
    Fits φ 0 0 ∧ ¬ Fits φ 1 0 ∧
    Decides φ 0 true ∧ ¬ Decides φ 1 true ∧ Decides φ 1 false ∧ ¬ Decides φ 0 false ∧
    Corrects φ 0 (some 0) ∧ ¬ Corrects φ 1 (some 0) ∧
    Corrects φ 1 none ∧ ¬ Corrects φ 0 none := by
  intro φ
  have good := fits_zero φ
  have bad := one_impossible φ (origin_zero k)
  exact ⟨good, fun h => bad ⟨0, h⟩, ⟨fun _ => ⟨0, good⟩, fun _ => rfl⟩,
    fun h => bad (h.mp rfl), ⟨fun h => Bool.noConfusion h, fun h => (bad h).elim⟩,
    fun h => Bool.noConfusion (h.mpr ⟨0, good⟩), good, fun h => bad ⟨0, h⟩,
    bad, fun h => h ⟨0, good⟩⟩

end SHIGURE.Ariadne.Specialization
