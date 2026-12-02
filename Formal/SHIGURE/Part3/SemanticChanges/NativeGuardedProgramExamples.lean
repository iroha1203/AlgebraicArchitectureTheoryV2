import Formal.SHIGURE.Part3.SemanticChanges.NativeGuardedProgramTerms
import Formal.SHIGURE.Part1.Chapter1Examples

/-!
# Strict binding and repeated positions in the native program judgment

The Boolean model from Chapter 1 has a missing nullary partial primitive.
An initializer calling it blocks a strict binding even when the body reads an
older variable. With a defined initializer, the actual occurrences and their
renamings decide which coordinate is read.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.NativeCartesian.GuardedExamples

/-- The partial signature from Chapter 1 with no additional required Laws. -/
def theory : Theory := ⟨Chapter1.Partial.signature, Empty, Empty.elim⟩

/-- The model has two distinguishable values and an empty nullary domain. -/
def model : Model theory := ⟨Chapter1.Partial.undefinedStructure Bool, fun i => nomatch i⟩

/-- The body reads its original argument and ignores the undefined initializer. -/
def ignoredMissing : Term theory.signature [()] () :=
  Term.letBind Chapter1.Partial.missing (.var (.there .here))

/-- The exact native guard is accepted even when the strict term has no value. -/
theorem ignoredMissing_genuine :
    let program : GuardedTerm theory ignoredMissing.defined () := ⟨ignoredMissing, .refl _, .refl _⟩
    ProgramTerm.GenuineGuarded (programInputPoints theory) model ignoredMissing
      ((evaluation theory).predicate model ignoredMissing.defined) ((evaluation theory).guarded model program) := by
  intro program
  exact genuineGuarded_evaluation model program

/-- No ambient total arrow can represent the strict binding on the inhabited
Boolean input. Such an arrow would produce a value of the missing operation. -/
theorem ignoredMissing_not_total (f : ((rule theory).input [()]).obj ((rule theory).carrier model) ⟶
    (rule theory).view.obj ((rule theory).carrier model ())) :
    ¬ ProgramTerm.Represents (programInputPoints theory) model ignoredMissing f := by
  intro represented
  let P : (programInputPoints theory).Probe := ⟨PUnit.unit⟩
  let e : Assignment (ProgramTerm.ProbeValue (programInputPoints theory) model P) [()] :=
    .cons (↾fun _ => true) .empty
  have native := (evaluates_iff_native model P ignoredMissing e _).1 (represented P e)
  obtain ⟨x, hx, _⟩ := (Term.evaluates_let_iff _ _ model.obj (assignmentAtPoint e) _).1 native
  exact Chapter1.Partial.missing_no_value Bool (assignmentAtPoint e) x hx

/-- Giving the ignored missing initializer the full ambient guard fails the
actual partial-term judgment for every choice of value on that domain. -/
theorem ignoredMissing_rejects_full_guard
    (f : ((rule theory).input [()]).obj ((rule theory).carrier model) ⟶
      (rule theory).view.obj ((rule theory).carrier model ())) :
    ¬ ProgramTerm.GenuineGuarded (programInputPoints theory) model ignoredMissing
      (MonoOver.mk (𝟙 (((rule theory).input [()]).obj ((rule theory).carrier model)))) f := by
  intro formed
  apply ignoredMissing_not_total f
  intro P e
  exact (formed.representsGuarded (programInputPoints theory) model P e _).2
    ⟨ProgramTerm.tuple _ _ P e, Category.comp_id _, rfl⟩

/-- Bind the second argument and read the original first occurrence under the binder. -/
def keepFirst : Term theory.signature [(),()] () :=
  (Term.var (.there .here) : Term theory.signature [(),()] ()).letBind (.var (.there .here))

/-- An original position of the two-argument input, displayed as a native arrow. -/
private def coordinate (i : Var [(),()] ()) :
    ((rule theory).input [(),()]).obj ((rule theory).carrier model) ⟶
      (rule theory).view.obj ((rule theory).carrier model ()) :=
  ↾fun (xs : Assignment model.obj.carrier [(),()]) => xs i

/-- With a defined initializer, the old first variable is still available in the body. -/
theorem keepFirst_represents :
    ProgramTerm.Represents (programInputPoints theory) model keepFirst (coordinate .here) := by
  intro P e
  apply (evaluates_iff_native model P keepFirst e _).2
  exact ⟨(assignmentAtPoint e) (.there .here), rfl, rfl⟩

/-- Replacing the value by the initializer's distinct coordinate is rejected
on the tuple with entries true and false. -/
theorem keepFirst_rejects_second :
    ¬ ProgramTerm.Represents (programInputPoints theory) model keepFirst (coordinate (.there .here)) := by
  intro wrong
  have eq := ProgramTerm.represents_unique _ model keepFirst keepFirst_represents wrong
  let e : Assignment model.obj.carrier [(),()] := .cons true (.cons false .empty)
  have ne : true = false := congrArg
    (fun f : Assignment model.obj.carrier [(),()] ⟶ Bool => f e) eq
  cases ne

/-- A renaming may repeat a position even when the context has identical sorts. -/
private def repeatSecond : Renaming [(),()] [(),()]
  | _, .here => .there .here
  | _, .there .here => .there .here
  | _, .there (.there i) => nomatch i

/-- Repeating the second position changes the original first variable to the
second one and preserves the binding of the untouched fresh head. -/
theorem keepFirst_renamed_represents_second :
    ProgramTerm.Represents (programInputPoints theory) model (keepFirst.rename repeatSecond)
      (coordinate (.there .here)) := by
  intro P e
  apply (evaluates_iff_native model P _ e _).2
  exact ⟨(assignmentAtPoint e) (.there .here), rfl, rfl⟩

end SHIGURE.SemanticChanges.NativeCartesian.GuardedExamples
