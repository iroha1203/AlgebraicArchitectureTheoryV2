import Formal.SHIGURE.Part4.Ariadne.ThirdShift
import Formal.SHIGURE.Part7.LocalReconstruction.RepairSelected

/-! # Distinct local solutions over the same frozen edge (Theorem 22.5)

## Implementation notes

Fix both vertices and forbid changing the edge. The two vertex labels
of Proposition 11.5a give an isomorphism over the identity of one
physical repair. The chosen inverse on objects has to separate them.
-/

noncomputable section

namespace SHIGURE.Reconstruction.RepairRule.Native.LabelExample

open CategoryTheory Ariadne Ariadne.ThreeExample
attribute [local instance] ActionRule.output

/-- The target shift is genuinely nonzero in the projection kernel. -/
theorem nonzero : shift ≠ 0 := by
  intro h
  have ht : selection.act (shift .q) = tau := target
  rw [h] at ht
  exact (one_ne_zero (α := ZMod 3)) ht.symm

/-- Insert the specified label using the full inverse to the physical comparison. -/
def enter (t : selection.C0) :
    Local frame layout ∅ (J := selection.A) (Equiv.refl selection.C0) :=
  (physicalEquivalence frame layout ∅ (J := selection.A)
    (Equiv.refl selection.C0) t).inverse.obj repair

/-- Compute both the lift in the tower and the entire shift label. -/
theorem recover (t : selection.C0) :
    physicalObjects frame layout ∅ (J := selection.A) (Equiv.refl selection.C0) (enter t) =
      (repair, t) :=
  physical_inverse frame layout ∅ (J := selection.A) (Equiv.refl selection.C0) t repair

/-- Changing the origin at the target cannot leave the local solution identical. -/
theorem distinct : enter shift ≠ enter 0 := by
  intro h
  have hs := recover shift
  rw [h, recover] at hs
  exact nonzero (congrArg Prod.snd hs.symm)

/-- The two distinct solutions still have the very same forbidden edge. -/
theorem same_repair (t : selection.C0) :
    (physical frame layout ∅ (J := selection.A) (Equiv.refl selection.C0)).obj (enter t) =
      repair :=
  congrArg Prod.fst (recover t)

/-- An isomorphism with a specified physical image exists by full faithfulness. -/
private theorem recover_iso {X Y : Type*} [Category* X] [Category* Y]
    (F : X ⥤ Y) (p : F.FullyFaithful) {a b : X} (h : F.obj a = F.obj b) :
    ∃ f : a ≅ b, F.map f.hom = eqToHom h :=
  ⟨p.preimageIso (eqToIso h), p.map_preimage (eqToHom h)⟩

/-- The two local solutions remain isomorphic over the identical physical
comparison, even though their target labels differ. -/
theorem change_physical :
    ∃ f : enter shift ≅ enter 0,
      (physical frame layout ∅ (J := selection.A) (Equiv.refl selection.C0)).map f.hom =
        eqToHom ((same_repair shift).trans (same_repair 0).symm) :=
  recover_iso (physical frame layout ∅ (J := selection.A) (Equiv.refl selection.C0))
    (physicalEquivalence frame layout ∅ (J := selection.A)
      (Equiv.refl selection.C0) 0).fullyFaithfulFunctor
    ((same_repair shift).trans (same_repair 0).symm)

end SHIGURE.Reconstruction.RepairRule.Native.LabelExample
