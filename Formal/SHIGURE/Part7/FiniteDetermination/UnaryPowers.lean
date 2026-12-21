import Formal.SHIGURE.Part1.Chapter2Examples
import Formal.SHIGURE.Part1.PositiveLogic
import Formal.SHIGURE.Part1.GraphDerivations
import Mathlib.Data.Set.Finite.Basic

/-! # Unary translations with the same one-point table (Chapters 7 and 23)

The terms below give actual interpretations of the unrestricted theory
of one unary operation. Their totality fields are syntactic derivations.
The successor model separates the classes after taking the quotient by
mutual derivability. The one-point model identifies every value graph.

## Implementation notes

Use the Chapter 7 quotient of syntactic interpretations for the unbounded translation
example in §23.1. Distinct raw terms could still denote the same theory morphism.
Evaluation on the successor model separates their classes, while the finite one-point
table records identical graphs.
-/

namespace SHIGURE.FiniteDetermination.UnaryPowers

open CategoryTheory Chapter2.IdempotentSwap

/-- A one-step application at the original argument position. -/
def applyF (t : Term signature [()] ()) : Term signature [()] () :=
  .app (.total ()) (t.argsCons Term.argsNil)

/-- The translation of the sole operation at exponent zero is the input itself. -/
def power : ℕ → Term signature [()] ()
  | 0 => .var .here
  | n + 1 => applyF (power n)

/-- An arbitrary endofunction supplies a model of the same unrestricted theory. -/
def model (X : Type) (f : X → X) : Model unrestricted :=
  ⟨{ carrier := fun _ => X
     total := fun _ xs => f (xs .here)
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q }, fun n => nomatch n⟩

/-- Evaluation at a single concrete argument. -/
def graph {X : Type} (f : X → X) (n : ℕ) (x y : X) : Prop :=
  (power n).graph.Holds (model X f).obj (Assignment.cons y (Assignment.cons x Assignment.empty))

/-- Evaluate the nested argument first to obtain the natural iterate at the root. -/
private theorem evaluate {X : Type} (f : X → X) (x : X) (n : ℕ) :
    (power n).Evaluates (model X f).obj (Assignment.cons x Assignment.empty) (f^[n] x) := by
  induction n with
  | zero => exact (Term.evaluates_var_iff _ _ _ _).2 rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (Term.evaluates_app_iff _ _ _ _ _).2
    refine ⟨Assignment.cons (f^[n] x) Assignment.empty, ?_, (Structure.graph_total_iff _ _ _ _).2 rfl⟩
    intro s i
    cases i with
    | here => exact ih
    | there j => exact nomatch j

/-- The graph is exactly that of the indicated iterate, including at exponent zero. -/
theorem graph_iff {X : Type} (f : X → X) (n : ℕ) (x y : X) :
    graph f n x y ↔ f^[n] x = y := by
  unfold graph
  rw [Term.holds_graph_iff, Term.mem_eval_iff]
  exact ⟨(power n).evaluates_unique _ _ (evaluate f x n), fun h => h ▸ evaluate f x n⟩

/-- On a singleton even different exponents give the same table at every entry. -/
theorem singleton (m n : ℕ) (x y : Unit) :
    graph id m x y ↔ graph id n x y := by
  rw [graph_iff, graph_iff]

/-- In the successor model the value at zero reads back the exponent. -/
theorem successor (n y : ℕ) : graph Nat.succ n 0 y ↔ n = y := by
  rw [graph_iff]
  have h : Nat.succ^[n] 0 = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  rw [h]

/-- Direct membership and nonmembership at the same argument. -/
theorem graph_test : graph Nat.succ 1 0 1 ∧ ¬ graph Nat.succ 1 0 0 :=
  ⟨(successor 1 1).mpr rfl, fun h => Nat.one_ne_zero ((successor 1 0).mp h)⟩

/-- Introduce the witness already bound by the unary totality derivation. -/
private def introduce {Γ : List signature.SortType} {p : Formula signature Γ}
    {q : Formula signature (() :: Γ)} (x : Var Γ ())
    (d : Derivation unrestricted p (q.rename (Renaming.openHead x))) :
    Derivation unrestricted p q.ex :=
  .cut d (Derivation.existsIntro (T := unrestricted) q x)

/-- Transport the observed graph conjunct through the computed renaming equation. -/
private def useRight {Γ : List signature.SortType} {p q r : Formula signature Γ}
    (h : q = r) : Derivation unrestricted (p.conj q) r := by
  subst r
  exact .andRight _ _

/-- The argument is evaluated before the primitive output is bound.
Opening the two existential binders in the opposite order proves the
totality rule needed for a nested application. -/
private def applyTotal (t : Term signature [()] ())
    (d : Derivation unrestricted .truth t.defined) :
    Derivation unrestricted .truth (applyF t).defined := by
  let body : Formula signature [(), (), ()] :=
    ((t.graphAt (fun i => .there (.there i)) .here).conj .truth).conj
      (.atom (.graph (.total ()) (Var.inLeft [(), ()]) (.there .here)))
  change Derivation unrestricted .truth body.ex.ex
  have h : Derivation unrestricted .truth (GraphAxiom.hasOutput (.total ())) :=
    Derivation.graph (T := unrestricted) (.totality ())
  let useValue : Renaming [()] [(), ()] := Var.inLeft [()]
  refine .cut d ?_
  apply Derivation.existsElimPlain
  refine .cut (.andIntro (.refl _) (.cut (.truth _) (.rename useValue h))) ?_
  rw [GraphAxiom.hasOutput_eq_ex_graph, Formula.rename_ex]
  apply Derivation.existsElim
  simp only [Formula.rename_ex]
  apply introduce .here
  simp only [Formula.rename_ex]
  apply introduce (.there .here)
  simp only [body, unrestricted, Term.graph_eq_graphAt, Formula.rename_conj,
    Formula.rename_truth, Term.graphAt_rename, Formula.rename_atom, Atomic.rename_graph]
  refine .andIntro (.andIntro ?_ (.truth _)) ?_
  · apply Derivation.andLeft
  · apply useRight
    congr 3
    funext s v
    cases v with
    | here => rfl
    | there i => exact nomatch i

/-- A derivation, independent of the choice of a model, for every exponent. -/
def total : ∀ n : ℕ, Derivation unrestricted .truth (power n).defined
  | 0 => .cut (.eqRefl .here) (Derivation.existsIntro (T := unrestricted) (power 0).graph .here)
  | n + 1 => applyTotal (power n) (total n)

/-- Each power determines an unrestricted endointerpretation with the identity sort map. -/
def interpretation (n : ℕ) : Interpretation unrestricted unrestricted where
  onSort := id
  translation := {
    operation := fun
      | .total _ => power n
      | .partialOp p => nomatch p
      | .quantity q => nomatch q
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p }
  total _ := total n
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l := nomatch l

/-- The categorical morphism records the operation-word translation. -/
def arrow (n : ℕ) : unrestricted ⟶ unrestricted :=
  Theory.ofInterpretation (interpretation n)

/-- The quotient by derivable equivalence still distinguishes all these words. -/
theorem arrow_injective : Function.Injective arrow := by
  intro m n h
  have same := (Theory.ofInterpretation_eq_iff (interpretation m) (interpretation n)).1 h
  have derivable : Derivation.Equivalent unrestricted (power m).graph (power n).graph :=
    same.translation_equivalent.operation_graph (.total ())
  obtain ⟨d⟩ := derivable.forward
  have holds : graph Nat.succ n 0 m := d.sound _ (model ℕ Nat.succ).property _
    ((successor m m).2 rfl)
  exact ((successor n m).1 holds).symm

/-- The representative interpretations themselves are pairwise distinct. -/
theorem interpretation_injective : Function.Injective interpretation :=
  fun _ _ h => arrow_injective (congrArg Theory.ofInterpretation h)

/-- Every finite list of allowed theory arrows misses a power. -/
theorem missing (l : List (unrestricted ⟶ unrestricted)) : ∃ n, arrow n ∉ l := by
  classical
  by_contra! h
  apply Set.infinite_range_of_injective arrow_injective
  apply l.toFinset.finite_toSet.subset
  rintro _ ⟨n,rfl⟩
  exact List.mem_toFinset.mpr (h n)

/-- Restricting the list at the level of representatives cannot exhaust the classes either. -/
theorem missing_representative (l : List (Interpretation unrestricted unrestricted)) :
    ∃ n, ∀ u ∈ l, ¬ (interpretation n).Equivalent u := by
  obtain ⟨n,h⟩ := missing (l.map Theory.ofInterpretation)
  exact ⟨n, fun u hu he => h (List.mem_map.mpr
    ⟨u, hu, (Theory.ofInterpretation_eq_iff _ _).2 he.symm⟩)⟩

end SHIGURE.FiniteDetermination.UnaryPowers
