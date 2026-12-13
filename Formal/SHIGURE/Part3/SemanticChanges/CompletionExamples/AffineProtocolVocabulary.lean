import Formal.SHIGURE.Part1.FixedModels

/-! # The written infinite affine protocol of Example 7.11

## Implementation notes

The parameter is a shared carrier sort, rather than part of an operation's
name. Its zero and addition are fixed primitive structure, so the three
protocol Laws can be written in the existing Part I term language. A separate
fixed observation sort receives the constant readouts. The vocabulary has all
natural-number state sorts; no finite truncation enters its definition.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

/-- Example 7.11 has countably many states and two shared fixed sorts. -/
inductive SortName : Type u
  | state (n : ℕ)
  | parameter
  | observation

/-- Parameter arithmetic, translations, connecting maps, and constant observations. -/
inductive Symbol : Type u
  | zero
  | add
  | translate (n : ℕ)
  | down (n : ℕ)
  | read (n : ℕ)

/-- The original typed primitive vocabulary, including the shared parameter input. -/
def signature : Signature.{u} where
  SortType := SortName
  Total := Symbol
  totalArity
    | .zero => ⟨[], .parameter⟩
    | .add => ⟨[.parameter, .parameter], .parameter⟩
    | .translate n => ⟨[.state n, .parameter], .state n⟩
    | .down n => ⟨[.state (n + 1)], .state n⟩
    | .read n => ⟨[.state n], .observation⟩
  Rel := PEmpty
  relInputs e := nomatch e
  Partial := PEmpty
  partialArity e := nomatch e
  Quantity := PEmpty
  quantityArity e := nomatch e

/-- Example 7.11 signature helper. The empty partial alphabet discharges the partial domain and
value obligations in Construction 7.5. -/
instance : IsEmpty signature.Partial := ⟨fun e => nomatch e⟩

/-- The fixed zero parameter, in any original input context. -/
def zeroTerm {Γ : List SortName.{u}} : Term signature Γ .parameter :=
  Term.app (sig := signature) (Γ := Γ) (Operation.total Symbol.zero)
    (fun {s} (i : Var ([] : List SortName.{u}) s) => nomatch i)

/-- Parameter addition is a primitive of the common fixed reduct. -/
def addTerm {Γ : List SortName.{u}} (x y : Term signature Γ .parameter) :
    Term signature Γ .parameter :=
  Term.app (sig := signature) (Γ := Γ) (Operation.total Symbol.add)
    (x.argsCons (y.argsCons Term.argsNil))

/-- The state translation takes both its original state and parameter arguments. -/
def translateTerm (n : ℕ) {Γ : List SortName.{u}}
    (x : Term signature Γ (.state n)) (p : Term signature Γ .parameter) :
    Term signature Γ (.state n) :=
  Term.app (sig := signature) (Γ := Γ) (Operation.total (Symbol.translate n))
    (x.argsCons (p.argsCons Term.argsNil))

/-- The connecting operation has the adjacent original state sorts. -/
def downTerm (n : ℕ) {Γ : List SortName.{u}}
    (x : Term signature Γ (.state (n + 1))) : Term signature Γ (.state n) :=
  Term.app (sig := signature) (Γ := Γ) (Operation.total (Symbol.down n))
    (x.argsCons Term.argsNil)

/-- The three stated Law families have one instance at every natural-number index. -/
inductive LawName : Type u
  | zero (n : ℕ)
  | addition (n : ℕ)
  | down (n : ℕ)

/-- Example 7.11 Law constructor. A single state variable at level n and the shared zero term
express the identity of translation by zero. -/
def zeroLaw (n : ℕ) : Law signature.{u} :=
  Law.equality (translateTerm n (Γ := [.state n]) (.var .here) zeroTerm) (.var .here)

/-- Translating by the sum equals the two successive translations. -/
def additionLaw (n : ℕ) : Law signature.{u} :=
  let x : Term signature [.state n, .parameter, .parameter] (.state n) := .var .here
  let p : Term signature [.state n, .parameter, .parameter] .parameter := .var (.there .here)
  let q : Term signature [.state n, .parameter, .parameter] .parameter := .var (.there (.there .here))
  Law.equality (translateTerm n x (addTerm p q))
    (translateTerm n (translateTerm n x q) p)

/-- Connecting adjacent stages doubles the shared translation parameter. -/
def downLaw (n : ℕ) : Law signature.{u} :=
  let x : Term signature [.state (n + 1), .parameter] (.state (n + 1)) := .var .here
  let p : Term signature [.state (n + 1), .parameter] .parameter := .var (.there .here)
  Law.equality (downTerm n (translateTerm (n + 1) x p))
    (translateTerm n (downTerm n x) (addTerm p p))

/-- The Part I theory imposes exactly the three original protocol Law families. -/
def theory : Theory.{u} := ⟨signature, LawName, fun name => match name with
  | .zero n => zeroLaw n
  | .addition n => additionLaw n
  | .down n => downLaw n⟩

/-- The fixed vocabulary keeps the parameter and constant observation carriers. -/
inductive FixedSort : Type u
  | parameter
  | observation

/-- Zero and addition belong to the fixed parameter structure. -/
inductive FixedSymbol : Type u
  | zero
  | add

/-- The shared reduct has no state operations and retains both parameter primitives. -/
def fixedSignature : Signature.{u} where
  SortType := FixedSort
  Total := FixedSymbol
  totalArity
    | .zero => ⟨[], .parameter⟩
    | .add => ⟨[.parameter, .parameter], .parameter⟩
  Rel := PEmpty
  relInputs e := nomatch e
  Partial := PEmpty
  partialArity e := nomatch e
  Quantity := PEmpty
  quantityArity e := nomatch e

/-- Include the actual shared structure without duplicating either fixed sort. -/
def fixedNames : Subsignature fixedSignature.{u} signature.{u} := by
  let names : SignatureNames fixedSignature signature := {
    onSort := fun s => match s with
      | .parameter => .parameter
      | .observation => .observation
    onTotal := fun s => match s with
      | .zero => .zero
      | .add => .add
    totalArity := fun s => by cases s <;> rfl
    onRel := fun e => nomatch e
    relInputs := fun e => nomatch e
    onPartial := fun e => nomatch e
    partialArity := fun e => nomatch e
    onQuantity := fun e => nomatch e
    quantityArity := fun e => nomatch e }
  refine ⟨names, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b same
    cases a <;> cases b <;> cases same <;> rfl
  · intro a b same
    cases a <;> cases b <;> cases same <;> rfl
  · intro e; exact nomatch e
  · intro e; exact nomatch e
  · intro e; exact nomatch e

end SHIGURE.SemanticChanges.AffineProtocol
