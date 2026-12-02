import Formal.SHIGURE.Part3.SemanticChanges.StageValueSemantics
import Formal.SHIGURE.Part3.SemanticChanges.OrderedPrimitiveInputs

/-!
# Original constructor interpretations in a realization mode

Definition 4.1 and Setting 7.1 specify how a mode reads the permitted terms and
formulas. Its open calculations may retain a typed tensor expression, a context
of local sections or a polynomial before they are read on an actual input. The
fold below passes each written primitive name together with its actual model
span or mono to the owning operation. Reading takes place after forming the
whole expression. Availability is required only for selected translations.

An instance identifies a particular mathematical interpretation through its
concrete constructor operations. The algebraic signature alone does not prove
that an implementation computes any independently prescribed interpretation.
-/

open CategoryTheory

universe u v w t h d a b k j z

namespace SHIGURE.SemanticChanges.OriginalProgram

open ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}

abbrev Input (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) (Γ : List S.SortType) :=
  (r.input Γ).obj (r.carrier B)

abbrev Carrier (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) (s : S.SortType) :=
  r.view.obj (r.carrier B s)

/-- The actual span of the written primitive, using exactly its designated guard and value. -/
def actualHead (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) :
    (op : Operation S) → AmbientPartial (Input r B op.arity.inputs) (Carrier r B op.arity.output)
  | .total f => ⟨MonoOver.mk (𝟙 _), r.total B f⟩
  | .quantity q => ⟨MonoOver.mk (𝟙 _), r.quantity B q⟩
  | .partialOp p => ⟨r.domain B p, r.partialValue B p⟩

/-- A predicate name from the original vocabulary and its input profile. -/
inductive PredicateName (S : Signature.{u})
  | relation (name : S.Rel)
  | domain (name : S.Partial)

def PredicateName.inputs : PredicateName S → List S.SortType
  | .relation j => S.relInputs j
  | .domain p => (S.partialArity p).inputs

/-- The mono supplied by the model at this very name. -/
def actualPredicate (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) :
    (n : PredicateName S) → MonoOver (Input r B n.inputs)
  | .relation j => r.relation B j
  | .domain p => r.domain B p

/-- The original operations of a given interpretation rule at one model. The
context of a head is open until the named primitive has been applied. -/
structure Algebra (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) where
  Val : List S.SortType → S.SortType → Type a
  Pred : List S.SortType → Type b
  HeadContext : List S.SortType → List S.SortType → Type k
  PositionContext : List S.SortType → List S.SortType → Type j
  var {Γ s} : Var Γ s → Val Γ s
  args {Γ Δ} : Assignment (Val Γ) Δ → HeadContext Γ Δ
  cut {Γ} (op : Operation S) : HeadContext Γ op.arity.inputs →
    AmbientPartial (Input r B op.arity.inputs) (Carrier r B op.arity.output) → Val Γ op.arity.output
  strictBind {Γ s a} : Val Γ a → Val (a :: Γ) s → Val Γ s
  positions {Γ Δ} : Renaming Δ Γ → PositionContext Γ Δ
  equality {Γ s} : Var Γ s → Var Γ s → Pred Γ
  testMono {Γ} (n : PredicateName S) : PositionContext Γ n.inputs → MonoOver (Input r B n.inputs) → Pred Γ
  testGraph {Γ} (op : Operation S) : PositionContext Γ op.arity.inputs → Var Γ op.arity.output →
    AmbientPartial (Input r B op.arity.inputs) (Carrier r B op.arity.output) → Pred Γ
  truth (Γ : List S.SortType) : Pred Γ
  falsehood (Γ : List S.SortType) : Pred Γ
  conjunction {Γ} : Pred Γ → Pred Γ → Pred Γ
  disjunction {Γ} : Pred Γ → Pred Γ → Pred Γ
  existsVar {Γ} (s : S.SortType) : Pred (s :: Γ) → Pred Γ
  /-- The mode's input correspondence at this actual word and object. -/
  Context (Γ : List S.SortType) (X : r.Ambient)
    (word : orderedCarrierWord r (Γ.map (r.carrier B)) ⟶ X) (epi : Epi word) : Type z
  /-- The original target context carries the target rule's own presentation. -/
  target (Γ : List S.SortType) :
    Context Γ (Input r B Γ) (orderedInputPresentation r Γ (r.carrier B)) inferInstance
  observeVal {Γ s X word epi} : Context Γ X word epi → Val Γ s → Option (StageValue X (Carrier r B s))
  observePred {Γ X word epi} : Context Γ X word epi → Pred Γ → Option (Sieve X)

namespace Algebra

variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O} (R : Algebra r B)

/-- Interpret the original AST. Primitive applications keep all original arguments and
use the model span at the very name appearing in the syntax. -/
def foldTerm : {Γ : List S.SortType} → {s : S.SortType} → Term S Γ s → R.Val Γ s
  | _, _, .var i => R.var i
  | _, _, .app op ts => R.cut op (R.args ⟨fun j => foldTerm (ts j)⟩) (actualHead r B op)
  | _, _, .letBind t body => R.strictBind (foldTerm t) (foldTerm body)

/-- Read the indicated occurrences against the original named mono or graph. -/
def foldAtom {Γ : List S.SortType} : Atomic S Γ → R.Pred Γ
  | .eq i j => R.equality i j
  | .rel j ρ => R.testMono (.relation j) (R.positions (@ρ)) (actualPredicate r B (.relation j))
  | .domain p ρ => R.testMono (.domain p) (R.positions (@ρ)) (actualPredicate r B (.domain p))
  | .graph op ρ out => R.testGraph op (R.positions (@ρ)) out (actualHead r B op)

/-- The positive constructors use the operations of the owning logic. -/
def foldFormula : {Γ : List S.SortType} → Formula S Γ → R.Pred Γ
  | _, .atom a => R.foldAtom a
  | Γ, .truth => R.truth Γ
  | Γ, .falsehood => R.falsehood Γ
  | _, .conj φ ψ => R.conjunction (foldFormula φ) (foldFormula ψ)
  | _, .disj φ ψ => R.disjunction (foldFormula φ) (foldFormula ψ)
  | _, .ex φ => R.existsVar _ (foldFormula φ)

/-- Read the whole written term on this actual context after all its constructors. -/
def readTerm {Γ s X word epi} (c : R.Context Γ X word epi) (t : Term S Γ s) :=
  R.observeVal c (R.foldTerm t)

/-- Read the whole written formula on the same actual input. -/
def readFormula {Γ X word epi} (c : R.Context Γ X word epi) (φ : Formula S Γ) :=
  R.observePred c (R.foldFormula φ)

end Algebra

end SHIGURE.SemanticChanges.OriginalProgram
