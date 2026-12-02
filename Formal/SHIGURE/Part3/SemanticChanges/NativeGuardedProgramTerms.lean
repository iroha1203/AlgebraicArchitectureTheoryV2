import Formal.SHIGURE.Part3.SemanticChanges.GenuineGuardedProgramTerms
import Formal.SHIGURE.Part3.SemanticChanges.NativeCartesianTermProbes

/-!
# Native partial programs on arbitrary parameter spaces

Every point of a native displayed guard is an actual lift of a singleton
tuple. Consequently every native guarded term enters the ambient formation
judgment of Construction 7.5. On an arbitrary parameter space its entire
ambient value graph is given by Part I evaluation at each parameter.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {T : Theory.{u}} (B : Model T) {Γ : List T.signature.SortType} {s : T.signature.SortType}

/-- For an arbitrary displayed native subobject, each domain point itself
is a singleton test lift. Equality on these lifts determines the whole arrow. -/
theorem guardDetects (m : MonoOver (((rule T).input Γ).obj ((rule T).carrier B))) :
    ProgramTerm.GuardDetects (programInputPoints T) B m := by
  intro Y f g test
  apply ConcreteCategory.hom_ext (C := Type u)
  intro x
  let P : (programInputPoints T).Probe := ⟨PUnit.unit⟩
  let k : (programInputPoints T).probe.obj P ⟶ m.obj.left := ↾fun _ => x
  let xs : Assignment B.obj.carrier Γ := m.arrow x
  let e : Assignment (ProgramTerm.ProbeValue (programInputPoints T) B P) Γ :=
    ⟨fun i => ↾fun _ => xs i⟩
  have hk : k ≫ m.arrow = ProgramTerm.tuple (programInputPoints T) B P e := rfl
  exact congrArg (fun z : (PUnit.{u+1} : Type u) ⟶ Y => z PUnit.unit) (test P e k hk)

/-- Both native guard derivations, with detection of all actual domain
points, give ambient formation for every selected native guarded program. -/
theorem genuineGuarded_evaluation {p : Formula T.signature Γ} (term : GuardedTerm T p s) :
    ProgramTerm.GenuineGuarded (programInputPoints T) B term.term
      ((evaluation T).predicate B p) ((evaluation T).guarded B (p := p) term) :=
  .detected term.term (guardDetects B _) (representsGuarded_evaluation B term)

/-- At every native parameter space the actual partial arrow has precisely the
graphs of its written term at each parameter. The lift is constructed on the
same displayed guard to which the value arrow of the native evaluator belongs. -/
theorem guarded_stageGraph_iff {p : Formula T.signature Γ} (term : GuardedTerm T p s)
    {Z : Type u} (x : Z ⟶ Assignment B.obj.carrier Γ) (y : Z ⟶ B.obj.carrier s) :
    ProgramTerm.StageGraph ((evaluation T).predicate B p) ((evaluation T).guarded B (p := p) term) x y ↔
      ∀ z : Z, term.term.Evaluates B.obj (x z) (y z) := by
  constructor
  · rintro ⟨k, hk, hv⟩ z
    have he : (k z).val = x z := congrArg (fun f : Z ⟶ Assignment B.obj.carrier Γ => f z) hk
    have hy : Interpretation.definedValue B.obj term.term (k z).val
        (term.defined.sound B.obj B.property (k z).val (k z).property) = y z :=
      congrArg (fun f : Z ⟶ B.obj.carrier s => f z) hv
    rw [← he, ← hy]
    exact Interpretation.evaluates_definedValue _ _ _ _
  · intro h
    have inGuard (z : Z) : p.Holds B.obj (x z) := by
      apply term.inDomain.sound B.obj B.property (x z)
      exact ⟨y z, (term.term.holds_graph_iff B.obj (x z) _).2 ((term.term.mem_eval_iff B.obj (x z) _).2 (h z))⟩
    let k : Z ⟶ {a : Assignment B.obj.carrier Γ // p.Holds B.obj a} := ↾fun z => ⟨x z, inGuard z⟩
    refine ⟨k, rfl, ?_⟩
    apply ConcreteCategory.hom_ext (C := Type u)
    intro z
    exact Term.evaluates_unique B.obj term.term (x z)
      (Interpretation.evaluates_definedValue _ _ _ (term.defined.sound B.obj B.property _ (inGuard z))) (h z)

end SHIGURE.SemanticChanges.NativeCartesian
