import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTables

/-! # Evaluating the original syntax on finite carriers (Theorem 23.2)

## Implementation notes

Evaluation uses the actual positive formulas of Part 1, including witnesses
for bound variables on empty or repeated sorts. A translated term is tested
by its graph formula. Thus a partial primitive with no output can never
contribute a spurious witness to a comparison. The ordered search of raw
worlds does not inspect proofs of the semantic specification.
-/

universe u

namespace SHIGURE.FiniteDetermination.Search

open Observation Reconstruction

/-- Check implication between two primitive truth values. -/
def implies (p q : Bool) : Bool := decide (p = true → q = true)

/-- Implication is tested at each particular tuple. -/
theorem implies_iff (p q : Bool) : implies p q = true ↔ (p = true → q = true) :=
  decide_eq_true_iff

namespace Inventory

variable {T : Theory.{u}} (d : Inventory T) (w : World d.frame)
variable {Γ : List T.signature.SortType} {s : T.signature.SortType}

/-- Compare one graph entry, including both total operation families. -/
def graph : (o : Operation T.signature) → Assignment d.frame.carrier o.arity.inputs →
    d.frame.carrier o.arity.output → Bool
  | .total f, a, y => @decide _ (d.data.carrierEq _ (w.total f a) y)
  | .partialOp p, a, y =>
    letI := d.data.carrierEq (T.signature.partialArity p).output
    decide (w.partialOp p a = some y)
  | .quantity q, a, y => @decide _ (d.data.carrierEq _ (w.quantity q a) y)

/-- Literal graph lookup agrees with the Part 1 graph in all three cases. -/
theorem graph_iff (o : Operation T.signature) (a : Assignment d.frame.carrier o.arity.inputs)
    (y : d.frame.carrier o.arity.output) :
    d.graph w o a y = true ↔ w.model.Graph o a y := by
  letI := d.data.carrierEq
  cases o with
  | total f => exact decide_eq_true_iff.trans (w.model.graph_total_iff f a y).symm
  | partialOp p => exact decide_eq_true_iff.trans (w.graph_partial p a y).symm
  | quantity q => exact decide_eq_true_iff.trans (w.model.graph_quantity_iff q a y).symm

/-- Read an atomic formula in the candidate tables. -/
def atomic (a : Atomic T.signature Γ) (e : Assignment d.frame.carrier Γ) : Bool :=
  match a with
  | .eq x y => @decide _ (d.data.carrierEq _ (e x) (e y))
  | .rel r ρ => w.relation r (e.pull ρ)
  | .domain p ρ => (w.partialOp p (e.pull ρ)).isSome
  | .graph o ρ y => d.graph w o (e.pull ρ) (e y)

/-- All four atomic tests use the original interpretation. -/
theorem atomic_iff (a : Atomic T.signature Γ) (e : Assignment d.frame.carrier Γ) :
    d.atomic w a e = true ↔ a.Holds w.model e := by
  letI := d.data.carrierEq
  cases a with
  | eq x y => exact decide_eq_true_iff
  | rel | domain => rfl
  | graph o ρ y => exact d.graph_iff w o _ _

/-- Interpreting existential quantification by search needs no distinguished choice. -/
def formula : {Γ : List T.signature.SortType} → Formula T.signature Γ →
    Assignment d.frame.carrier Γ → Bool
  | _, .atom a, e => d.atomic w a e
  | _, .truth, _ => true
  | _, .falsehood, _ => false
  | _, .conj p q, e => formula p e && formula q e
  | _, .disj p q, e => formula p e || formula q e
  | _, @Formula.ex _ _ t p, e =>
    (d.data.carrier t).values.any fun x => formula p (.cons x e)

/-- The finite traversal tests every possible witness on its specified carrier. -/
theorem formula_iff (p : Formula T.signature Γ) (e : Assignment d.frame.carrier Γ) :
    d.formula w p e = true ↔ p.Holds w.model e := by
  induction p with
  | atom a => exact d.atomic_iff w a e
  | truth => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | falsehood => exact ⟨fun h => Bool.false_ne_true h, False.elim⟩
  | conj p q hp hq =>
    change (d.formula w p e && d.formula w q e) = true ↔ p.Holds w.model e ∧ q.Holds w.model e
    rw [Bool.and_eq_true, hp, hq]
  | disj p q hp hq =>
    change (d.formula w p e || d.formula w q e) = true ↔ p.Holds w.model e ∨ q.Holds w.model e
    rw [Bool.or_eq_true, hp, hq]
  | ex p ih => exact (any_iff (d.data.carrier _) _).trans (exists_congr fun x => ih (.cons x e))

/-- Evaluate an operation word at a specified input and proposed output, allowing
all partial applications and strict bindings in the original syntax. -/
def term (t : Term T.signature Γ s) (e : Assignment d.frame.carrier Γ)
    (y : d.frame.carrier s) : Bool := d.formula w t.graph (.cons y e)

/-- This computation tests the native evaluation relation, including undefined terms. -/
theorem term_iff (t : Term T.signature Γ s) (e : Assignment d.frame.carrier Γ)
    (y : d.frame.carrier s) : d.term w t e y = true ↔ t.Evaluates w.model e y :=
  (d.formula_iff w t.graph _).trans ((t.holds_graph_iff _ _ _).trans (t.mem_eval_iff _ _ _))

/-- Scan the entire context of a Law, including its antecedent. -/
def law (l : Law T.signature) : Bool :=
  (d.data.tuples l.context).values.all fun e =>
    implies (d.formula w l.input e) (d.formula w l.conclusion e)

/-- Checking a Law by finite enumeration is both necessary and sufficient. -/
theorem law_iff (l : Law T.signature) : d.law w l = true ↔ l.Holds w.model := by
  rw [law, all_iff, Law.holds_iff]
  exact forall_congr' fun e => (implies_iff _ _).trans
    (imp_congr (d.formula_iff w _ e) (d.formula_iff w _ e))

/-- A single Law test has the same meaning on the primitive tables of Theorem 22.2. -/
theorem law_local_iff (l : Law T.signature) :
    d.law w l = true ↔ Primitive.satisfies (Primitive.read w.model) l :=
  (d.law_iff w l).trans (Primitive.satisfies_read _ _).symm

/-- The complete finite test for modelhood on this fixed frame. -/
def lawful : Bool := d.laws.values.all fun i => d.law w (T.law i)

/-- No Law may be skipped, even if several names have the same formula. -/
theorem lawful_iff : d.lawful w = true ↔ T.Holds w.model := by
  rw [lawful, all_iff, Theory.holds_iff]
  exact forall_congr' fun _ => d.law_iff w _

/-- Record a failure of any of the original primitive Laws. -/
def lawScan (tag : Check := .law) : Scan (fun w : World d.frame => T.Holds w.model) :=
  Scan.test tag d.lawful d.lawful_iff

/-- Output records for this one theory, before imposing diagram and evaluation conditions. -/
abbrev Lawful := {w : World d.frame // T.Holds w.model}

/-- Enumerate all native structures passing the Law test, together with their assignments. -/
def models : Enumeration d.Lawful := (d.lawScan .law).solutions d.candidates

/-- Read the accepted table as a model in the actual category. -/
def native (a : d.Lawful) : Model T := ⟨a.val.model, a.property⟩

/-- Every structure with the specified carriers and named values occurs, and its
primitive reading reassembles to the same native model. -/
theorem native_complete (M : Model T) (h : M.obj.carrier = d.frame.carrier)
    (z : ∀ i, d.frame.Value i) :
    ∃ a ∈ d.models.values, d.native a = M ∧ a.val.slot = z ∧
      (LocalModel.read (d.native a)).assemble = M := by
  obtain ⟨w, _, he, hz⟩ := d.exhaustive M.obj h z
  let a : d.Lawful := ⟨w, he.symm ▸ M.property⟩
  have eq : d.native a = M := by
    exact CategoryTheory.ObjectProperty.FullSubcategory.ext he
  exact ⟨a, d.models.complete a, eq, hz, (LocalModel.assemble_read _).trans eq⟩

end Inventory

end SHIGURE.FiniteDetermination.Search
