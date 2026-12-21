import Formal.SHIGURE.Part7.LocalReconstruction.PrimitiveTables

/-! # Local interpretation of terms and Laws (Construction 22.1, Theorem 22.2)

## Implementation notes

Evaluate the Part 1 syntax by recursion on the original terms and formulas.
In particular a strict binding requires a value even when the body ignores
it. All existential quantifiers range over the given carriers. The local
conditions make sense on tables before an operation has been assembled.
-/

universe u

namespace SHIGURE.Reconstruction
namespace Primitive

variable {σ : Signature.{u}} {X : σ.SortType → Type u} {Γ : List σ.SortType}
  {s : σ.SortType} (a : Primitive (σ := σ) X)

/-- Construction 22.1, finite relational composition for terms. -/
def evaluates : {Γ : List σ.SortType} → {s : σ.SortType} →
    Term σ Γ s → Assignment X Γ → X s → Prop
  | _, _, .var i, e, y => e i = y
  | _, _, .app op args, e, y =>
    ∃ x : Assignment X op.arity.inputs,
      (∀ {t} (i : Var op.arity.inputs t), evaluates (args i) e (x i)) ∧ graph a op x y
  | _, _, @Term.letBind _ _ t _ init body, e, y =>
    ∃ x : X t, evaluates init e x ∧ evaluates body (.cons x e) y

/-- All atomic formulas have readings on the raw slots. -/
def atom (p : Atomic σ Γ) (e : Assignment X Γ) : Prop :=
  match p with
  | .eq i j => e i = e j
  | .rel r ρ => e.pull ρ ∈ relation a r
  | .domain p ρ => e.pull ρ ∈ domain a p
  | .graph op ρ i => graph a op (e.pull ρ) (e i)

/-- Construction 22.1 uses positive formulas with no distinguished existential choices. -/
def holds : {Γ : List σ.SortType} → Formula σ Γ → Assignment X Γ → Prop
  | _, .atom p, e => atom a p e
  | _, .truth, _ => True
  | _, .falsehood, _ => False
  | _, .conj p q, e => holds p e ∧ holds q e
  | _, .disj p q, e => holds p e ∨ holds q e
  | _, @Formula.ex _ _ t p, e => ∃ x : X t, holds p (.cons x e)

/-- The sequent condition at every input, including those on infinite carriers. -/
def satisfies (l : Law σ) : Prop :=
  ∀ e, holds a l.input e → holds a l.conclusion e

/-- Reading a term and evaluating using local graphs agrees with ordinary evaluation. -/
theorem evaluates_read (A : Structure σ) (t : Term σ Γ s)
    (e : Assignment A.carrier Γ) (y : A.carrier s) :
    evaluates (read A) t e y ↔ t.Evaluates A e y := by
  induction t with
  | var => rfl
  | app o args ih =>
    simp only [evaluates, Term.Evaluates, graph_read, ih]
  | letBind t b iht ihb =>
    simp only [evaluates, Term.Evaluates, iht, ihb]

/-- Theorem 22.2, truth of each atomic formula is preserved and reflected. -/
theorem atom_read (A : Structure σ) (p : Atomic σ Γ) (e : Assignment A.carrier Γ) :
    atom (read A) p e ↔ p.Holds A e := by
  cases p with
  | graph op ρ i => exact graph_read A op _ _
  | _ => rfl

/-- Theorem 22.2, the same assignment and witnesses work in both directions. -/
theorem holds_read (A : Structure σ) (p : Formula σ Γ) (e : Assignment A.carrier Γ) :
    holds (read A) p e ↔ p.Holds A e := by
  induction p with
  | atom p => exact atom_read A p e
  | truth | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | ex p ih => exact exists_congr fun x => ih (.cons x e)

/-- In particular reading preserves and reflects the full sequent at all inputs. -/
theorem satisfies_read (A : Structure σ) (l : Law σ) :
    satisfies (read A) l ↔ l.Holds A := by
  simp only [satisfies, holds_read, Law.holds_iff]

/-- Assembly on valid graph tables preserves the denotation of every term. -/
theorem evaluates_assemble (h : Valid a) (t : Term σ Γ s) (e : Assignment X Γ) (y : X s) :
    evaluates a t e y ↔ t.Evaluates (assemble a h) e y := by
  exact (congrArg (fun b => evaluates b t e y) (read_assemble a h).symm).to_iff.trans
    (evaluates_read (assemble a h) t e y)

/-- Assembly on valid graph tables preserves and reflects every positive formula. -/
theorem holds_assemble (h : Valid a) (p : Formula σ Γ) (e : Assignment X Γ) :
    holds a p e ↔ p.Holds (assemble a h) e :=
  (congrArg (fun b => holds b p e) (read_assemble a h).symm).to_iff.trans
    (holds_read (assemble a h) p e)

/-- The local Law test is both necessary and sufficient on the assembled structure. -/
theorem satisfies_assemble (h : Valid a) (l : Law σ) :
    satisfies a l ↔ l.Holds (assemble a h) :=
  (congrArg (fun b => satisfies b l) (read_assemble a h).symm).to_iff.trans
    (satisfies_read (assemble a h) l)

end Primitive

/-- Construction 22.1. A carrier family and independent tables subject to conditions 1–3. -/
structure LocalModel (T : Theory.{u}) where
  /-- Carrier sets, without size, inhabitedness or finiteness assumptions. -/
  carrier : T.signature.SortType → Type u
  /-- Raw tables on these carriers. -/
  tables : Primitive (σ := T.signature) carrier
  /-- Total and partial graph conditions. -/
  valid : Primitive.Valid tables
  /-- Every required sequent is tested directly on the tables. -/
  laws : ∀ n, Primitive.satisfies tables (T.law n)

namespace LocalModel

variable {T : Theory.{u}}

/-- The object part of the reading functor of Theorem 22.2. -/
def read (A : Model T) : LocalModel T :=
  ⟨A.obj.carrier, Primitive.read A.obj, Primitive.valid_read A.obj,
    fun n => (Primitive.satisfies_read _ _).mpr (A.property n)⟩

/-- The object part of assembly, using only the three local conditions. -/
noncomputable def assemble (a : LocalModel T) : Model T :=
  ⟨Primitive.assemble a.tables a.valid,
    fun n => (Primitive.satisfies_assemble _ _ _).mp (a.laws n)⟩

/-- Theorem 22.2, assembly after reading keeps the named carriers and operations. -/
@[simp] theorem assemble_read (A : Model T) : (read A).assemble = A := by
  cases A with
  | mk A h =>
    exact congrArg_subtype (Primitive.assemble_read A)
where
  congrArg_subtype {A B : Structure T.signature} {p : T.modelProperty A} {q : T.modelProperty B}
      (h : A = B) : (⟨A, p⟩ : Model T) = ⟨B, q⟩ := by cases h; rfl

/-- Local objects on the same carriers are determined by the values in their finite tables. -/
theorem ext_tables {a b : LocalModel T} (h : a.carrier = b.carrier)
    (e : HEq a.tables b.tables) : a = b := by
  cases a
  cases b
  cases h
  cases e
  rfl

/-- Theorem 22.2, every local object is recovered on every finite support. -/
@[simp] theorem read_assemble (a : LocalModel T) : read a.assemble = a :=
  ext_tables rfl (heq_of_eq (Primitive.read_assemble a.tables a.valid))

/-- Local object assembly is unique even before identifying isomorphic carriers. -/
noncomputable def objectEquiv (T : Theory.{u}) : Model T ≃ LocalModel T where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble

end LocalModel
end SHIGURE.Reconstruction
