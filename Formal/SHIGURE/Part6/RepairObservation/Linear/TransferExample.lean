import Formal.SHIGURE.Part6.RepairObservation.Linear.Recode
import Formal.SHIGURE.Part6.RepairObservation.Linear.ReplyChange
import Formal.SHIGURE.Part6.RepairObservation.Linear.OptimalTransfer

/-! # Testing the history and input conditions of §21.9

## Implementation notes

The off-path test distinguishes conversion on all histories from
simulation starting at the empty history. The Boolean procedure compensates
for the reversal of the two reply values. It needs a second reading
only on the true branch. Restriction to the false input removes the
longer run, even though the restricted procedure remains correct.
-/

namespace SHIGURE.Query.Decision.TransferExample

/-- A rule stopping immediately whose value also distinguishes nonempty
histories, which are unreachable from the initial instruction. -/
def stop : Rule (fun _ : Unit => Unit) Bool :=
  fun h => some (.inr (!h.isEmpty))

/-- The two ways to translate differ at an unreachable history.
Only the direct output change is required to be reversible there. -/
theorem off_path :
    let h : History (fun _ : Unit => Unit) := [⟨(),()⟩]
    recode id stop h = some (.inr true) ∧
    translateRule id (fun _ => id) id stop h = some (.inr false) :=
  ⟨rfl,rfl⟩

/-- Ask once at false and twice at true. The final answer names the
original input. -/
def test : Rule (fun _ : Unit => Bool) Bool
  | [] => some (.inl ())
  | [⟨_,false⟩] => some (.inr false)
  | [⟨_,true⟩] => some (.inl ())
  | _ => some (.inr true)

/-- Correct execution on the two original inputs. -/
theorem correct : Correct (fun _ => id) (fun x z => z = x) test := by
  intro x
  cases x
  · exact ⟨[()],false,.ask rfl (.stop rfl),rfl⟩
  · exact ⟨[(),()],true,.ask rfl (.ask rfl (.stop rfl)),rfl⟩

/-- Reversing the two possible replies requires converting the history.
Ignoring this change returns the wrong value already at false. -/
theorem changed_reply :
    Correct (fun _ => Bool.not) (fun x z => z = x) (readRule (fun _ => Bool.not) test) ∧
      ¬ Correct (fun _ => Bool.not) (fun x z => z = x) test := by
  constructor
  · exact (correct_readRule_iff (fun _ => Bool.not) (q := fun _ => id)
      (fun _ x => Bool.not_not x) _ _).mpr correct
  · intro hc
    have run : Runs (fun _ => Bool.not) test false [] [(),()] true :=
      .ask rfl (.ask rfl (.stop rfl))
    exact Bool.noConfusion (hc.valid_of_runs run)

/-- An actual restriction may strictly reduce the individual worst count. -/
theorem restriction :
    let rule := translateRule id (fun _ => id) id test
    Correct (fun _ (_ : Unit) => false) (fun _ z => z = false) rule ∧
    worstCount (fun _ (_ : Unit) => false) rule < worstCount (fun _ => id) test := by
  intro rule
  have short (x : Unit) : Runs (fun _ (_ : Unit) => false) rule x [] [()] false :=
    .ask rfl (.stop rfl)
  have long : Runs (fun _ => id) test true [] [(),()] true :=
    .ask rfl (.ask rfl (.stop rfl))
  refine ⟨fun x => ⟨[()],false,short x,rfl⟩,lt_of_lt_of_le ?_ long.length_le_worstCount⟩
  refine lt_of_le_of_lt (b := 1) (worstCount_le_iff.mpr ?_) ?_
  · intro x js z run
    rw [(run.unique (short x)).1]
    exact le_rfl
  · exact_mod_cast (show 1 < [(),()].length from Nat.lt_succ_self _)

end SHIGURE.Query.Decision.TransferExample
