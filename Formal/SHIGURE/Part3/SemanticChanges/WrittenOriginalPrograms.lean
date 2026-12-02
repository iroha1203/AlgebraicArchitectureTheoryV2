import Formal.SHIGURE.Part3.SemanticChanges.OriginalProgramAlgebra
import Formal.SHIGURE.Part3.SemanticChanges.WrittenStageComputations

/-!
# The ordered-input evaluator as a concrete original program algebra

This realization retains the open syntax and checks each primitive span or mono
received by a constructor against its named model primitive. Its observation
runs the ordered-input evaluator on the indicated actual word quotient.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.WrittenStage

open OriginalProgram ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (M : Mode.{u,v,w,t,h,d,hp,dp} r B)

/-- Reconstruct the literal term and formula, retaining only original primitive
arguments, before applying the particular ordered-input interpretation. -/
noncomputable def Mode.originalAlgebra : Algebra r B := by
  classical
  exact {
    Val Γ s := Option (Term S Γ s)
    Pred Γ := Option (Formula S Γ)
    HeadContext Γ Δ := Option (Assignment (Term S Γ) Δ)
    PositionContext Γ Δ := Assignment (Var Γ) Δ
    var i := some (.var i)
    args {_Γ Δ} ts := collect Δ (fun i => ts i)
    cut op ts span := if span = actualHead r B op then ts.map (fun args => .app op (fun i => args i)) else none
    strictBind init body := do return .letBind (← init) (← body)
    positions ρ := ⟨fun i => ρ i⟩
    equality i j := some (.atom (.eq i j))
    testMono := fun n => match n with
      | .relation j => fun pos m => if m = r.relation B j then some (.atom (.rel j (fun i => pos i))) else none
      | .domain p => fun pos m => if m = r.domain B p then some (.atom (.domain p (fun i => pos i))) else none
    testGraph op pos out span := if span = actualHead r B op then some (.atom (.graph op (fun i => pos i) out)) else none
    truth _ := some .truth
    falsehood _ := some .falsehood
    conjunction p q := do return .conj (← p) (← q)
    disjunction p q := do return .disj (← p) (← q)
    existsVar _ p := p.map .ex
    Context _ _ _ _ := Unit
    target _ := ()
    observeVal {_Γ _s _X word epi} _ t := t.bind (fun t => foldTerm M t ⟨word, epi⟩)
    observePred {_Γ _X word epi} _ p := p.bind (fun p => foldFormula M p ⟨word, epi⟩) }

/-- Reification of all original constructors retains the entire written term. -/
theorem originalAlgebra_foldTerm {Γ : List S.SortType} {s} (t : Term S Γ s) :
    M.originalAlgebra.foldTerm t = some t := by
  induction t with
  | var i => rfl
  | app op args ih =>
    classical
    let children : Assignment (Term S _) op.arity.inputs := ⟨@args⟩
    have allArgs : collect _ (fun j => M.originalAlgebra.foldTerm (args j)) = some children :=
      (collect_eq_some_iff _ children).mpr fun j => ih j
    change (if actualHead r B op = actualHead r B op then
      (collect _ (fun j => M.originalAlgebra.foldTerm (args j))).map (fun a => Term.app op (fun j => a j))
      else none) = _
    rw [if_pos rfl, allArgs]; rfl
  | letBind init body hi hb => rw [Algebra.foldTerm, hi, hb]; rfl

/-- The checked atomic tests retain their named mono, span, and original variable positions. -/
theorem originalAlgebra_foldAtom {Γ : List S.SortType} (a : Atomic S Γ) :
    M.originalAlgebra.foldAtom a = some (.atom a) := by
  cases a <;> simp [Algebra.foldAtom, Mode.originalAlgebra, actualPredicate]

/-- Reification under every positive connective retains the written formula. -/
theorem originalAlgebra_foldFormula {Γ : List S.SortType} (p : Formula S Γ) :
    M.originalAlgebra.foldFormula p = some p := by
  induction p with
  | atom a => exact originalAlgebra_foldAtom M a
  | truth | falsehood => rfl
  | conj p q hp hq => rw [Algebra.foldFormula, hp, hq]; rfl
  | disj p q hp hq => rw [Algebra.foldFormula, hp, hq]; rfl
  | ex p hp => rw [Algebra.foldFormula, hp]; rfl

/-- The original term runs on precisely the word and input of the given view. -/
theorem originalAlgebra_readTerm {Γ : List S.SortType} {s X} (e : View r B Γ X) (t : Term S Γ s) :
    M.originalAlgebra.readTerm (Γ := Γ) (X := X) (word := e.word) (epi := e.epi) () t = foldTerm M t e := by
  rw [Algebra.readTerm, originalAlgebra_foldTerm]
  rfl

/-- The original formula runs on precisely the same input view. -/
theorem originalAlgebra_readFormula {Γ : List S.SortType} {X} (e : View r B Γ X) (p : Formula S Γ) :
    M.originalAlgebra.readFormula (Γ := Γ) (X := X) (word := e.word) (epi := e.epi) () p = foldFormula M p e := by
  rw [Algebra.readFormula, originalAlgebra_foldFormula]
  rfl

/-- A named head on another presentation of its input applies the actual primitive
after the unique compatible map between the inputs. -/
theorem foldTerm_primitive_atView (op : Operation S) {X : r.Ambient} (e : View r B op.arity.inputs X)
    (route : X ⟶ Input r B op.arity.inputs) (hw : wire M e (fun i => i) = some route) :
    foldTerm M (Term.primitive op) e = some ((StageValue.ofTotal route).comp (primitive r B op)) := by
  let vars : Assignment (Var op.arity.inputs) op.arity.inputs := ⟨fun i => i⟩
  let args : Assignment (Term S op.arity.inputs) op.arity.inputs := ⟨fun i => .var i⟩
  have hc : collect _ (fun i => placeTerm (args i) (fun j => some j)) = some args := collect_some args
  have hv : collect _ (fun i => asVariable (args i)) = some vars := collect_some vars
  unfold foldTerm Term.primitive
  rw [foldTermAt, hc]
  simp only [operands, hv]
  change ((wire M e (fun i => i)).map StageValue.ofTotal).map (·.comp (primitive r B op)) = _
  rw [hw]
  rfl

end SHIGURE.SemanticChanges.WrittenStage
