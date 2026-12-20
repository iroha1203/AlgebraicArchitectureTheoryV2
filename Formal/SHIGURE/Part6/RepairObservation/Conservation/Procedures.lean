import Formal.SHIGURE.Part6.RepairObservation.Conservation.Transport
import Formal.SHIGURE.Part6.RepairObservation.Linear.Transfer

/-! # Translating procedures that return the complete endpoint output

## Implementation notes

The target supplied to a client is part of the problem. The comparison
matches that target exactly and reads back each corresponding reply.
The output conversion is the functorial endpoint transport and never
inspects the unknown input.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory ConstrainedChanges
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (s : A ⥤ C) (t : B ⥤ D) (e : s ⋙ Q ≅ P ⋙ t)
open Query.Decision
variable {U U' J J' : Type*} {Y : J → Type*} {Y' : J' → Type*}
  {q : ∀ j, U → Y j} {q' : ∀ j, U' → Y' j}
  {b : U → B} {b' : U' → D} (u : U' → U) (i : J → J') (decode : ∀ j, Y' (i j) → Y j)
  (answers : ∀ j x', decode j (q' (i j) x') = q j (u x'))
  (target : ∀ x', t.obj (b (u x')) = b' x')

include answers in
/-- A concrete run transports every query, every answer and the chosen
identification with the specified target. Repetitions keep their full cost. -/
theorem translate_run [DecidableEq J'] {r : Rule Y (Reply P)}
    {js : List J} {z : Reply P} {x' : U'} (run : Runs q r (u x') [] js z) :
    Runs q' (translateRule i decode (send s t e) r) x' [] (js.map i) (send s t e z) ∧
      (js.map i).length = js.length :=
  ⟨run.translate i decode (send s t e) (fun j => answers j x') rfl,
    List.length_map i⟩

variable [s.EssSurj] [t.Full] [t.Faithful]

include target in
/-- The transported reply has exactly the endpoint required at the new input. -/
theorem transport_answer (x' : U') (z : Reply P) :
    Valid P (b (u x')) z → Valid Q (b' x') (send s t e z) := by
  rw [← target x']
  exact send_valid s t e _ z

include answers target in
/-- The translated rule is correct on all target inputs, for success and failure alike. -/
theorem translate_correct [DecidableEq J'] {r : Rule Y (Reply P)}
    (hc : Correct q (fun x => Valid P (b x)) r) :
    Correct q' (fun x => Valid Q (b' x)) (translateRule i decode (send s t e) r) :=
  translate_rule_correct u i decode (send s t e) answers
    (transport_answer s t e u target) hc

include e answers target in
/-- A comparison preserving the specified endpoint and available replies
bounds the new optimal cost by the original one. -/
theorem count_le :
    adaptiveCount q' (fun x => Valid Q (b' x)) ≤
      adaptiveCount q (fun x => Valid P (b x)) := by
  classical
  exact adaptiveCount_le_of_translation u i decode (send s t e) answers
    (transport_answer s t e u target)

end SHIGURE.Ariadne.Conservation.Target
