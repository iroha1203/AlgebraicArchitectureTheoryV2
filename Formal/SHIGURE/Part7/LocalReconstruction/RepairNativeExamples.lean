import Formal.SHIGURE.Part4.Ariadne.ActionLawTest
import Formal.SHIGURE.Part4.Ariadne.ThirdShift
import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeMaps

/-! # Two parallel loops in the native reading of Theorem 22.5

## Implementation notes

Use the two named loops of Proposition 11.5a with the translation group
of the three-element field. This keeps the projection kernel and both
transports fixed while the face comparison changes. Testing only the
operations at zero would miss the failure of constant maps. Testing only
the underlying paths would miss the nonzero face defect.

For (22.7), read the actual translation at the origin of the local
comparison graph. Both loops can be forbidden with their vertex free,
so a nonzero value survives even though the differential vanishes.
Fixing the vertex gives a separate test of the same comparison.
-/

namespace SHIGURE.Reconstruction.RepairRule.Native.Example

open CategoryTheory Ariadne Ariadne.CellExample Ariadne.ReferenceExample
open Ariadne.ThreeExample (Translations tau)

/-- The unit translation in the order-three example of Proposition 11.5a
gives a nonidentity comparison for the loop tests. -/
theorem tau_ne_one : tau ≠ 1 := one_ne_zero (α := ZMod 3)

/-- With trivial face comparison the pinned identity operations of
Proposition 11.5a pass every native Law. -/
theorem identity_holds :
    (theory (frame (1 : Translations))).Holds
      (raw (frame (1 : Translations)) (identityData Translations)) :=
  (holds_iff _ _).mpr ⟨(identity_allowed Translations).equivariant,
    (identity_allowed Translations).laws⟩

/-- Changing only the face comparison keeps all intertwining Laws of
Proposition 11.5a and invalidates the native theory. -/
theorem face_rejects_identity :
    (∀ e g, (law (frame tau) (.intertwine e g)).Holds
      (raw (frame tau) (identityData Translations))) ∧
    ¬ (theory (frame tau)).Holds (raw (frame tau) (identityData Translations)) :=
  ⟨(intertwining_iff _ _).mpr (identity_equivariant Translations),
    fun h => identity_fails Translations tau tau_ne_one ((holds_iff _ _).mp h).2⟩

/-- Replacing both operations by constants preserves their values at zero
and every face Law, but violates the native edge test of Proposition 11.5a. -/
theorem edges_reject_constants :
    ActionData.read (selection Translations) (constantData Translations).op =
      ActionData.read (selection Translations) (identityData Translations).op ∧
    (∀ f, (law (frame (1 : Translations)) (.face f)).Holds
      (raw (frame (1 : Translations)) (constantData Translations))) ∧
    ¬ (theory (frame (1 : Translations))).Holds
      (raw (frame (1 : Translations)) (constantData Translations)) :=
  ⟨rfl, (faces_iff _ _).mpr (constant_laws Translations),
    fun h => constant_fails Translations tau tau_ne_one ((holds_iff _ _).mp h).1⟩

/-- The signed correction from Lemma 11.3 on the second loop supplies
the regular target of Proposition 11.5a when that loop is permitted. -/
theorem right_allowed :
    ActionData.Allowed (frame tau) layout Set.univ
      (ActionData.affine (selection Translations) (rightOnly tau)) :=
  ActionData.allowed_affine ⟨⟨rightOnly tau, permitted tau⟩, right_equation tau⟩

/-- Correcting the right loop restores every native Law for the nonzero
defect. Forbidding the correction fails the separate scope test of (22.7). -/
theorem correction_holds :
    (theory (frame tau)).Holds (raw (frame tau) right_allowed.target.toActionData) ∧
    ¬ ActionData.Allowed (frame tau) layout ∅
      (ActionData.affine (selection Translations) (rightOnly tau)) := by
  refine ⟨(holds_iff _ _).mpr ⟨right_allowed.equivariant, right_allowed.laws⟩, ?_⟩
  intro h
  exact forbidden tau tau_ne_one ((ActionData.affine_pinned_iff _ _ _ _).mp h.pinned)

/-- The empty source satisfies the native Laws even at the nonzero
defect. Theorem 22.2 retains its unique change to the corrected target
and rules out a comparison in the opposite direction. -/
theorem empty_source :
    (theory (frame tau)).Holds
      (raw (frame tau) (Active.initialModel (frame tau)).toActionData) ∧
    (∀ f : (reading (frame tau)).obj (Active.initialModel (frame tau)) ⟶
        (reading (frame tau)).obj right_allowed.target,
      f = (reading (frame tau)).map right_allowed.change) ∧
    IsEmpty ((reading (frame tau)).obj right_allowed.target ⟶
      (reading (frame tau)).obj (Active.initialModel (frame tau))) := by
  refine ⟨(holds_iff _ _).mpr ⟨(Active.initialModel _).equivariant,
    (Active.initialModel _).laws⟩, ?_, ⟨?_⟩⟩
  · intro f
    let e := homEquiv (frame tau) (Active.initialModel _) right_allowed.target
    exact (e.apply_symm_apply f).symm.trans (congrArg e (Active.eq_state _))
  · intro f
    let e := homEquiv (frame tau) right_allowed.target (Active.initialModel _)
    exact (Active.initialModel_carrier_isEmpty (frame tau) vertex).elim
      ((e.symm f).app vertex (0 : (selection Translations).A vertex))

/-- Every graph entry for the loop comparison of Proposition 11.5a
records translation by the selected nonidentity element. -/
theorem shift_graph (x : Quiver.SingleObj Bool) (a b : (selection Translations).A x) :
    ((reading (frame (1 : Translations))).map (shiftIso Translations tau).hom).table.graph
      (sort (frame (1 : Translations)) x) ⟨a⟩ ⟨b⟩ ↔ a + coordinate x tau = b :=
  map_entry _ (shiftIso Translations tau).hom x a b

/-- Reading the origins recovers the actual comparison coefficient of
(22.7). It is nonzero with zero differential on both forbidden loops,
and the same translation fails the condition at the fixed vertex. -/
theorem shift_at_origin :
    let f := (reading (frame (1 : Translations))).map (shiftIso Translations tau).hom
    let b : (selection Translations).C0 := fun x =>
      (f.table.apply (sort (frame (1 : Translations)) x)
        ⟨(0 : (selection Translations).A x)⟩).down
    b = (RegularMap.comparisonEquiv (free_allowed Translations) (free_allowed Translations)
      ⟨shiftMap Translations tau, shift_pointed Translations tau⟩).b.val ∧
    b vertex ≠ 0 ∧
    (∀ e, (selection Translations).d0 b e = 0) ∧
    ¬ RegularMap.Pointed layout (shiftMap Translations tau) := by
  intro f b
  have hb : b = (shiftMap Translations tau).offset := by
    funext x
    have h := (shift_graph x 0 (0 + coordinate x tau)).mpr rfl
    rw [MapTable.graph_iff] at h
    exact congrArg ULift.down h
  rw [hb]
  exact ⟨rfl, shift_parameter Translations tau tau_ne_one, shift_differential Translations tau,
    not_pointed Translations tau tau_ne_one⟩

end SHIGURE.Reconstruction.RepairRule.Native.Example
