import Formal.SHIGURE.Part1.PositiveLogic

/-! # Syntactic totality of the composite applications used in the fixtures -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.ChartExampleDerivations

open SHIGURE

variable {U : Theory.{u}} {Γ : List U.signature.SortType}

/-- A typed variable supplies its own graph witness. -/
def variableDefined {s} (i : Var Γ s) : Derivation U .truth (Term.var i).defined := by
  rw [Term.defined_eq_ex_graph, Term.graph_eq_graphAt, Term.graphAt_var]
  let body : Formula U.signature (s :: Γ) := .atom (.eq (.there i) .here)
  have reflexive : Derivation U .truth (body.rename (Renaming.openHead i)) := by
    change Derivation U .truth (.atom (.eq i i))
    exact .eqRefl i
  exact .cut reflexive (.existsIntro body i)

/-- The strict identity binding uses its input for both existential witnesses. -/
def boundVariableDefined {s} (i : Var Γ s) :
    Derivation U .truth (Term.letBind (.var i) (.var .here)).defined := by
  rw [Term.defined_eq_ex_graph, Term.graph_eq_graphAt, Term.graphAt_letBind,
    Term.graphAt_var, Term.graphAt_var]
  let inner : Formula U.signature (s :: s :: Γ) :=
    Formula.conj (.atom (.eq (.there (.there i)) .here))
      (.atom (.eq .here (.there .here)))
  let outer : Formula U.signature (s :: Γ) := inner.ex
  change Derivation U .truth outer.ex
  have input : Derivation U .truth (outer.rename (Renaming.openHead i)) := by
    unfold outer
    rw [Formula.rename_ex]
    let body := inner.rename (Renaming.lift (Renaming.openHead i))
    have both : Derivation U .truth (body.rename (Renaming.openHead i)) := by
      change Derivation U .truth (Formula.conj (.atom (.eq i i)) (.atom (.eq i i)))
      exact .andIntro (.eqRefl i) (.eqRefl i)
    exact .cut both (.existsIntro body i)
  exact .cut input (.existsIntro outer i)

/-- Structural output existence and defined arguments give a derivation
of definedness for an application in the original syntax. -/
def applicationDefined (op : Operation U.signature)
    (total : Derivation U .truth (GraphAxiom.hasOutput op))
    (args : ∀ {s}, Var op.arity.inputs s → Term U.signature Γ s)
    (defined : ∀ {s} (i : Var op.arity.inputs s), Derivation U .truth (args i).defined) :
    Derivation U .truth (Term.app op args).defined := by
  let Λ := op.arity.inputs
  let Δ := Λ ++ Γ
  let E := op.arity.output :: Δ
  let names : Renaming Λ Δ := Var.inLeft Γ
  let ambient : Renaming Γ Δ := Var.shift Λ
  let namesE : Renaming Λ E := fun i => .there (names i)
  let ambientE : Renaming Γ E := fun i => .there (ambient i)
  let witnesses := Formula.witnessConjunction Λ (fun i => (args i).graph)
  let t : Term U.signature Γ op.arity.output := .app op args
  let target : Formula U.signature Δ := t.defined.rename ambient
  let atom : Formula U.signature E := .atom (.graph op namesE .here)
  have inputBlock : Derivation U .truth (Formula.existsMany Λ witnesses) :=
    .cut (Derivation.conjoinIntro _ defined) (Derivation.packExistences (fun i => (args i).graph))
  have hasResult : Derivation U (.truth : Formula U.signature Δ) atom.ex := by
    have h := total.rename names
    rw [GraphAxiom.hasOutput_eq_ex_graph, Formula.rename_ex, Formula.rename_atom, Atomic.rename_graph] at h
    exact h
  let body : Formula U.signature (Λ ++ E) :=
    (Formula.conjoin Λ fun i => (args i).graphAt (fun j => (ambientE j).shift Λ) (i.inLeft E)).conj
      (.atom (.graph op (Var.inLeft E) ((Var.here : Var E op.arity.output).shift Λ)))
  let insert : Renaming (Λ ++ E) E := Renaming.append namesE (fun i => i)
  have appendArgs : (Formula.conjoin Λ fun i => (args i).graphAt (fun j => (ambientE j).shift Λ)
      (i.inLeft E)).rename insert = witnesses.rename (fun i => .there i) := by
    unfold witnesses
    rw [Formula.rename_conjoin, Formula.witnessConjunction_eq_conjoin, Formula.rename_conjoin]
    apply congrArg (Formula.conjoin Λ)
    funext s i
    rw [Term.graphAt_rename, ← (args i).graphAt_eq_rename_graph ambient (names i), Term.graphAt_rename]
    have renameEq : (fun {a} (j : Var Γ a) => insert ((ambientE j).shift Λ)) =
        (fun {a} (j : Var Γ a) => Var.there (ambient j)) := by
      funext a j
      exact Renaming.append_id_shift namesE (ambientE j)
    exact congrArg₂ (fun (ρ : Renaming Γ E) (out : Var E s) => (args i).graphAt ρ out)
      renameEq (Renaming.append_inLeft namesE (fun j => j) i)
  have appendBody : body.rename insert = (witnesses.rename (fun i => .there i)).conj atom := by
    simp only [body, Formula.rename_conj, Formula.rename_atom, Atomic.rename_graph, appendArgs,
      insert, Renaming.append_inLeft, Renaming.append_id_shift, atom]
  have pack : Derivation U (body.rename insert) (Formula.existsMany Λ body) :=
    Derivation.existsManyIntro (T := U) namesE body
  rw [appendBody] at pack
  have introduces : Derivation U ((witnesses.rename (fun i => .there i)).conj atom)
      (t.graphAt ambientE (Var.here : Var E op.arity.output)) := by
    rw [show t = Term.app op args from rfl, Term.graphAt_app]
    exact pack
  have finish : Derivation U ((witnesses.rename (fun i => .there i)).conj atom)
      (target.rename (fun i => .there i)) := by
    rw [show target = t.defined.rename ambient from rfl, Formula.rename_comp]
    exact .cut introduces (Derivation.graphAtDefined t ambientE .here)
  have onWitnesses : Derivation U witnesses target :=
    .cut (.andIntro (.refl _) (.cut (.truth _) hasResult)) (.existsElim finish)
  exact .cut inputBlock (Derivation.existsManyElim onWitnesses)

/-- A total symbol supplies graph output existence by its structural rule. -/
def totalApplicationDefined (f : U.signature.Total)
    (args : ∀ {s}, Var (U.signature.totalArity f).inputs s → Term U.signature Γ s)
    (defined : ∀ {s} (i : Var (U.signature.totalArity f).inputs s), Derivation U .truth (args i).defined) :
    Derivation U .truth (Term.app (.total f) args).defined := by
  have total := Derivation.graph (T := U) (.totality f)
  rw [GraphAxiom.toLaw_totality] at total
  exact applicationDefined (.total f) total args defined

end SHIGURE.ConstrainedChanges.PolynomialCandidates.ChartExampleDerivations
