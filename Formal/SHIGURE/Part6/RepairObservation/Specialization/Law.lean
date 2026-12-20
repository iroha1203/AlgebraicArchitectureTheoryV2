import Formal.SHIGURE.Part6.RepairObservation.Specialization.Loop
import Mathlib.Tactic.Ring.Basic

/-! # Computing the actual law in Example 21.14

## Implementation notes

All inputs and shifts have one coordinate. Compute the difference of the
two actual path evaluations at every state, over any coefficient algebra
of the regular family. The selected-column correctness theorem then reads
this result in the generated matrix of (21.9).
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open Matrix Network Regular
variable {k U : Type*} [Field k] [CommRing U] (φ : Base k →+* U)

local notation "D" => Data.change φ (family k)
local notation "M" => Data.network (Data.change φ (family k))

/-- The only input restrictions are vacuous. -/
theorem valid (v : Unit → U) : (D).Valid layout v := by
  refine ⟨funext fun i => Empty.elim i, fun _ hf => False.elim hf, ?_⟩
  exact funext fun g => (g : Empty).elim

/-- Transport along the fixed loop is multiplication by the unit 1 - t. -/
theorem fixed_transport (x : Unit → U) :
    (M).M fixed x () = (1 - φ (parameter k)) * x () := by
  change (((family k).forward fixed).map φ *ᵥ x) () = _
  simp [mulVec, dotProduct, family, fixed]

/-- Transport along the movable loop is the identity. -/
theorem movable_transport (x : Unit → U) : (M).M movable x = x := by
  funext i
  cases i
  change (((family k).forward movable).map φ *ᵥ x) () = _
  simp [mulVec, dotProduct, family, movable]

/-- The fixed transport admits its specified regular inverse. -/
theorem transport_unit : (1 - φ (parameter k)) * φ (inverse k) = 1 := by
  simpa using congrArg φ (inverse_spec k)

/-- Both linear path products agree over every specialization. -/
theorem aligned : (D).Aligned := by
  intro f
  ext x
  change (M).M fixed ((M).M movable x) _ = (M).M movable ((M).M fixed x) _
  rw [movable_transport, movable_transport]

/-- The two reference translations are zero, so there is no hidden input
coefficient on either loop. -/
theorem translations_zero (v : Unit → U) : (M).translations v = 0 := by
  funext e i
  change φ 0 + (((0 : Matrix Unit Unit (Base k)).map φ) *ᵥ v) i = 0
  simp [mulVec, dotProduct]

/-- The specified face comparison acts by x ↦ x + v. -/
theorem comparison (v x : Unit → U) : (M).compare v () x () = x () + v () := by
  change φ 0 + (((1 : Matrix Unit Unit (Base k)).map φ) *ᵥ v) () + x () = _
  simp [mulVec, dotProduct, add_comm]

/-- The movable reference with a permitted correction acts by x ↦ x + h. -/
theorem corrected (v x : Unit → U) (h : Columns Unit layout Set.univ → U) :
    (spread layout Set.univ U Unit h movable + (M).edge v movable x) () =
      x () + h column := by
  have he : spread layout Set.univ U Unit h movable () = h column :=
    spread_apply layout Set.univ h column.1 ()
  rw [Primitives.edge, translations_zero, movable_transport, Pi.zero_apply, add_zero,
    Pi.add_apply, he, add_comm]

/-- Compute the signed difference on the actual paths at every state. -/
theorem discrepancy (v x : Unit → U) (h : Columns Unit layout Set.univ → U) :
    let a := (M).translations v + spread layout Set.univ U Unit h
    (M).compare v () (evaluate (M).M a (cells.left ()) x) () -
      evaluate (M).M a (cells.right ()) x () =
      v () - φ (parameter k) * h column := by
  dsimp only
  rw [comparison, translations_zero, zero_add]
  let a := spread layout Set.univ U Unit h
  have ha : a fixed = 0 := spread_zero layout Set.univ h fixed
    (fixed_disabled layout Set.univ fixed rfl)
  have he : a movable () = h column := spread_apply layout Set.univ h column.1 ()
  change ((M).M fixed ((M).M movable x + a movable) + a fixed) () + v () -
    ((M).M movable ((M).M fixed x + a fixed) + a movable) () = _
  rw [ha, add_zero, add_zero, movable_transport, movable_transport,
    fixed_transport, Pi.add_apply, Pi.add_apply, fixed_transport, he]
  ring

/-- The generated system on the single permitted coordinate is t h = v. -/
theorem equation_iff (v : Unit → U) (h : Columns Unit layout Set.univ → U) :
    let E := ((family k).equations layout Set.univ).map φ
    E.D *ᵥ h = E.b + E.B *ᵥ v ↔ φ (parameter k) * h column = v () := by
  dsimp only
  rw [← Data.equations_map, (D).repaired_iff layout Set.univ (aligned φ)]
  constructor
  · intro law
    have e := discrepancy φ v 0 h
    dsimp only at e
    rw [law, sub_self] at e
    exact (sub_eq_zero.mp e.symm).symm
  · intro ht f x
    change Unit at f
    cases f
    funext i
    cases i
    exact sub_eq_zero.mp ((discrepancy φ v x h).trans (by rw [ht, sub_self]))

end SHIGURE.Ariadne.Specialization
