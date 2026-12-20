import Formal.SHIGURE.Part6.RepairObservation.Conservation.Target

/-! # Transport of complete endpoint answers in §21.9

## Implementation notes

A successful answer is transported by the functor on endpoint fibers.
For the failure branch it suffices to reflect existence. Essential
surjectivity on source repairs and full faithfulness on target repairs
already give this, without needing equality of representatives.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory ConstrainedChanges
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (s : A ⥤ C) (t : B ⥤ D) (e : s ⋙ Q ≅ P ⋙ t)

/-- Transport a full reply along the comparison square, keeping its target. -/
def send : Reply P → Reply Q
  | none => none
  | some ⟨k,x⟩ => some ⟨t.obj k, (Endpoint.transport s t e k).obj x⟩

/-- Failure is reported by the same output symbol. -/
theorem send_none : send s t e none = none := rfl

/-- A successful output contains the transported source and target identification. -/
theorem send_some (k : B) (x : EndpointFiber P k) :
    send s t e (some ⟨k,x⟩) =
      some ⟨t.obj k, endpointFiberObj Q (t.obj k) (s.obj x.fst)
        (e.app x.fst ≪≫ t.mapIso x.iso)⟩ := rfl

/-- The transported witness acts on compatible triangles by the given source functor. -/
theorem send_arrow {k : B} {x y : EndpointFiber P k} (f : x ⟶ y) :
    ((Endpoint.transport s t e k).map f).fst = s.map f.fst := rfl

variable [s.EssSurj] [t.Full] [t.Faithful]

include e in
/-- Liftability of the target is preserved and reflected, even if the
source comparison is only essentially surjective on objects. -/
theorem lift_iff (k : B) :
    Nonempty (EndpointFiber P k) ↔ Nonempty (EndpointFiber Q (t.obj k)) := by
  constructor
  · exact Nonempty.map (Endpoint.transport s t e k).obj
  · rintro ⟨x⟩
    let a := s.objPreimage x.fst
    let i : t.obj (P.obj a) ≅ t.obj k :=
      (e.app a).symm ≪≫ Q.mapIso (s.objObjPreimageIso x.fst) ≪≫ x.iso
    let ff := Functor.FullyFaithful.ofFullyFaithful t
    exact ⟨endpointFiberObj P k a (ff.preimageIso i)⟩

/-- Both successful and failed answers are correct after transport. -/
theorem send_valid (k : B) (z : Reply P) :
    Valid P k z → Valid Q (t.obj k) (send s t e z) := by
  cases z with
  | none => exact fun h => not_nonempty_iff.mp fun x =>
      (not_nonempty_iff.mpr h) ((lift_iff s t e k).mpr x)
  | some z => exact fun h => congrArg t.obj ((valid_some k z).mp h)

end SHIGURE.Ariadne.Conservation.Target
