import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPresentation

/-!
# The six written primitive comparison equations

Construction 7.5 is a syntactic presentation: the two independent endpoint
theories are embedded into the amalgamated signature and the new `H_s`
symbols are used in actual positive Laws. Mixed realization interprets
these Laws by its endpoint structures and arbitrary allowable maps.

## Implementation notes

Fixed `H_s` are identity terms after the prescribed shared-sort equality.
The substitution on target terms maps each argument position separately,
so noninjective sort translations and repeated argument sorts are allowed.
Partial values use the existing value-graph equality under their specified
source-domain guard.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.SharedSignature

variable {S T : Signature.{u}} (fixed : SharedSignature S T)
variable (onSort : S.SortType → T.SortType)

/-- Embed every source primitive into the actual shared comparison signature. -/
def sourceNames : SignatureNames S (fixed.comparisonSignature onSort) where
  onSort := fixed.leftSort
  onTotal f := .inl (DeclarationAmalgam.left fixed.left.onTotal fixed.right.onTotal f)
  onRel := DeclarationAmalgam.left fixed.left.onRel fixed.right.onRel
  onPartial := DeclarationAmalgam.left fixed.left.onPartial fixed.right.onPartial
  onQuantity := DeclarationAmalgam.left fixed.left.onQuantity fixed.right.onQuantity
  totalArity _ := rfl
  relInputs _ := rfl
  partialArity _ := rfl
  quantityArity _ := rfl

/-- Embed every target primitive into the same signature without duplicating
any shared fixed declaration. -/
def targetNames : SignatureNames T (fixed.comparisonSignature onSort) where
  onSort := fixed.rightSort
  onTotal f := .inl (DeclarationAmalgam.right fixed.left.onTotal fixed.right.onTotal f)
  onRel := DeclarationAmalgam.right fixed.left.onRel fixed.right.onRel
  onPartial := DeclarationAmalgam.right fixed.left.onPartial fixed.right.onPartial
  onQuantity := DeclarationAmalgam.right fixed.left.onQuantity fixed.right.onQuantity
  totalArity _ := rfl
  relInputs _ := rfl
  partialArity _ := rfl
  quantityArity _ := rfl

/-- The sort translation fixes the chosen common subsignature. -/
def FixesSorts : Prop := ∀ s, onSort (fixed.left.onSort s) = fixed.right.onSort s

/-- A fixed source sort and its translated target sort are one comparison
sort, so its comparison is the identity term. -/
theorem fixedSort_eq (compatible : fixed.FixesSorts onSort) (s : S.SortType)
    (hs : s ∈ Set.range fixed.left.onSort) : fixed.leftSort s = fixed.rightSort (onSort s) := by
  obtain ⟨a, rfl⟩ := hs
  exact (fixed.sharedSort a).trans (congrArg fixed.rightSort (compatible a).symm)

/-- Apply the actual `H_s` symbol at variable sorts and the shared identity
term at fixed sorts, with no extra operation symbol for the latter. -/
noncomputable def applyComparison (compatible : fixed.FixesSorts onSort)
    {Γ : List (fixed.comparisonSignature onSort).SortType} (s : S.SortType)
    (x : Term (fixed.comparisonSignature onSort) Γ (fixed.leftSort s)) :
    Term (fixed.comparisonSignature onSort) Γ (fixed.rightSort (onSort s)) := by
  classical
  exact if hs : s ∈ Set.range fixed.left.onSort then
    cast (congrArg (fun q => Term (fixed.comparisonSignature onSort) Γ q)
      (fixed.fixedSort_eq onSort compatible s hs)) x
  else Term.app (sig := fixed.comparisonSignature onSort)
    (.total (comparisonSymbol fixed onSort ⟨s, hs⟩)) (Term.argsCons x Term.argsNil)

/-- Substitute every argument variable by its actual comparison term. -/
noncomputable def comparisonSubstitution (compatible : fixed.FixesSorts onSort)
    (Γ : List S.SortType) : Substitution (fixed.comparisonSignature onSort)
      ((Γ.map onSort).map fixed.rightSort) (Γ.map fixed.leftSort) :=
  let xs : Assignment
      (fun s => Term (fixed.comparisonSignature onSort) (Γ.map fixed.leftSort)
        (fixed.rightSort (onSort s))) Γ :=
    ⟨fun {s} i => fixed.applyComparison onSort compatible s (.var (i.mapSorts fixed.leftSort))⟩
  let ys : Assignment
      (fun t => Term (fixed.comparisonSignature onSort) (Γ.map fixed.leftSort) (fixed.rightSort t))
      (Γ.map onSort) := xs.mapSorts onSort
  let zs : Assignment
      (fun q => Term (fixed.comparisonSignature onSort) (Γ.map fixed.leftSort) q)
      ((Γ.map onSort).map fixed.rightSort) := ys.mapSorts fixed.rightSort
  ⟨zs.get⟩

/-- A primitive applied to precisely its own declared variable positions. -/
def primitiveTerm (op : Operation S) : Term S op.arity.inputs op.arity.output :=
  .app op (fun i => .var i)

variable {P Q : Theory.{u}} (shared : SharedSignature P.signature Q.signature)
variable (u : Interpretation P Q) (compatible : shared.FixesSorts u.onSort)

/-- The source value followed by its output comparison. -/
noncomputable def comparisonLeft (op : Operation P.signature) :
    Term (shared.comparisonSignature u.onSort)
      (op.arity.inputs.map shared.leftSort) (shared.rightSort (u.onSort op.arity.output)) :=
  shared.applyComparison u.onSort compatible op.arity.output
    ((shared.sourceNames u.onSort).term (primitiveTerm op))

/-- The translated target value after applying the comparison to every input. -/
noncomputable def comparisonRight (op : Operation P.signature) :
    Term (shared.comparisonSignature u.onSort)
      (op.arity.inputs.map shared.leftSort) (shared.rightSort (u.onSort op.arity.output)) :=
  ((shared.targetNames u.onSort).term (u.translation.operation op)).substitute
    (shared.comparisonSubstitution u.onSort compatible op.arity.inputs)

/-- The first written preservation equation of Construction 7.5. -/
noncomputable def totalComparisonLaw (f : P.signature.Total) : Law (shared.comparisonSignature u.onSort) :=
  Law.equality (comparisonLeft shared u compatible (.total f))
    (comparisonRight shared u compatible (.total f))

/-- The second equation: preserve the source relation into its translated
positive target formula, using the actual `H` substitution. -/
noncomputable def relationComparisonLaw (r : P.signature.Rel) : Law (shared.comparisonSignature u.onSort) :=
  ⟨(P.signature.relInputs r).map shared.leftSort,
    (shared.sourceNames u.onSort).formula (.atom (.rel r (fun i => i))),
    ((shared.targetNames u.onSort).formula (u.translation.relation r)).substitute
      (shared.comparisonSubstitution u.onSort compatible (P.signature.relInputs r))⟩

/-- The third equation: forward preservation of the specified partial domain. -/
noncomputable def domainComparisonLaw (p : P.signature.Partial) : Law (shared.comparisonSignature u.onSort) :=
  ⟨(P.signature.partialArity p).inputs.map shared.leftSort,
    (shared.sourceNames u.onSort).formula (.atom (.domain p (fun i => i))),
    ((shared.targetNames u.onSort).formula (u.translation.partialDomain p)).substitute
      (shared.comparisonSubstitution u.onSort compatible (P.signature.partialArity p).inputs)⟩

/-- The fourth equation: partial values commute on the declared source domain. -/
noncomputable def partialValueComparisonLaw (p : P.signature.Partial) : Law (shared.comparisonSignature u.onSort) :=
  ⟨(P.signature.partialArity p).inputs.map shared.leftSort,
    (shared.sourceNames u.onSort).formula (.atom (.domain p (fun i => i))),
    Formula.termEq (comparisonLeft shared u compatible (.partialOp p))
      (comparisonRight shared u compatible (.partialOp p))⟩

/-- The fifth equation: quantities commute with the comparison on their
value sort, including identity comparison at fixed value sorts. -/
noncomputable def quantityComparisonLaw (q : P.signature.Quantity) : Law (shared.comparisonSignature u.onSort) :=
  Law.equality (comparisonLeft shared u compatible (.quantity q))
    (comparisonRight shared u compatible (.quantity q))

/-- The sixth equation for a declared observation with fixed value sort.
Its output `H` term is the shared identity, giving `o₁ H = o₀`. -/
noncomputable def observationComparisonLaw (o : P.signature.Total)
    (_fixedValue : (P.signature.totalArity o).output ∈ Set.range shared.left.onSort) :
    Law (shared.comparisonSignature u.onSort) := totalComparisonLaw shared u compatible o

/-- The complete family of written comparison preservation formulas. -/
inductive ComparisonLawName where
  | total (f : P.signature.Total)
  | relation (r : P.signature.Rel)
  | domain (p : P.signature.Partial)
  | partialValue (p : P.signature.Partial)
  | quantity (q : P.signature.Quantity)
  | observation (o : P.signature.Total)
      (fixedValue : (P.signature.totalArity o).output ∈ Set.range shared.left.onSort)

/-- Evaluate a preservation-formula label into the actual positive Law syntax. -/
noncomputable def comparisonLaw : ComparisonLawName shared → Law (shared.comparisonSignature u.onSort)
  | .total f => totalComparisonLaw shared u compatible f
  | .relation r => relationComparisonLaw shared u compatible r
  | .domain p => domainComparisonLaw shared u compatible p
  | .partialValue p => partialValueComparisonLaw shared u compatible p
  | .quantity q => quantityComparisonLaw shared u compatible q
  | .observation o ho => observationComparisonLaw shared u compatible o ho

/-- Construction 7.5's written presentation: independent endpoint Laws plus
the actual six classes of preservation equations in the shared signature. -/
noncomputable def comparisonTheory : Theory.{u} where
  signature := shared.comparisonSignature u.onSort
  LawName := P.LawName ⊕ Q.LawName ⊕ ComparisonLawName shared
  law := Sum.elim ((shared.sourceNames u.onSort).law ∘ P.law)
    (Sum.elim ((shared.targetNames u.onSort).law ∘ Q.law) (comparisonLaw shared u compatible))

end SHIGURE.SemanticChanges.SharedSignature
