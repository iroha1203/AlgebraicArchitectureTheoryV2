import Formal.SHIGURE.Part1.SignatureNameComposition
import Formal.SHIGURE.Part1.GraphDerivations

/-! # Interpretations of all typed primitive names

The structural graph rules prove the required totality and both partial-domain
implications. No required Law is imposed on the source vocabulary.
-/

universe u

namespace SHIGURE

/-- A vocabulary with no required Laws; structural graph rules still apply. -/
def Signature.emptyTheory (K : Signature.{u}) : Theory.{u} where
  signature := K
  LawName := PEmpty
  law := PEmpty.elim

namespace SignatureNames

variable {K L : Signature.{u}} {T : Theory.{u}}

/-- Replace each operation by its named primitive with the original ordered arity. -/
def toTranslation (n : SignatureNames K L) : Translation K L n.onSort where
  operation op := Term.reindexedApp (n.operation op) (n.operationArity op).symm (fun i => .var i)
  relation r := (Formula.atom (.rel (n.onRel r) (fun i => i))).castContext (n.relInputs r).symm
  partialDomain p := (Formula.atom (.domain (n.onPartial p) (fun i => i))).castContext
    (congrArg Arity.inputs (n.partialArity p)).symm

/-- A retyped primitive replacement has exactly its original graph, by the
existing primitive graph derivations. -/
def reindexedOperationGraph (op : Operation T.signature) {a : Arity T.signature.SortType}
    (same : op.arity = a) {Γ : List T.signature.SortType}
    (ρ : Renaming a.inputs Γ) (y : Var Γ a.output) :
    Derivation T ((Term.reindexedApp op same (fun i => .var i)).graphAt ρ y)
      (.atom (.graph op (congrArg Arity.inputs same.symm ▸ ρ)
        (congrArg Arity.output same.symm ▸ y))) ×
    Derivation T (.atom (.graph op (congrArg Arity.inputs same.symm ▸ ρ)
        (congrArg Arity.output same.symm ▸ y)))
      ((Term.reindexedApp op same (fun i => .var i)).graphAt ρ y) := by
  cases same
  exact Derivation.primitiveGraph op ρ y

/-- Applying a retyped named relation to a tuple retains every argument position. -/
private theorem relation_rename {sig : Signature.{u}} (r : sig.Rel)
    {Λ Γ : List sig.SortType} (same : Λ = sig.relInputs r) (ρ : Renaming Λ Γ) :
    ((Formula.atom (.rel r (fun i => i))).castContext same.symm).rename ρ =
      .atom (.rel r (same ▸ ρ)) := by
  cases same
  rfl

/-- Applying a retyped partial-domain atom retains every argument position. -/
private theorem domain_rename {sig : Signature.{u}} (p : sig.Partial)
    {Λ Γ : List sig.SortType} (same : Λ = (sig.partialArity p).inputs) (ρ : Renaming Λ Γ) :
    ((Formula.atom (.domain p (fun i => i))).castContext same.symm).rename ρ =
      .atom (.domain p (same ▸ ρ)) := by
  cases same
  rfl

/-- Named replacement atoms and literal typed-name atoms are mutually derivable. -/
def atomicComparison (n : SignatureNames K T.signature) {Γ : List K.SortType}
    (a : Atomic K Γ) :
    Derivation T (n.toTranslation.atomic a) (n.formula (.atom a)) ×
    Derivation T (n.formula (.atom a)) (n.toTranslation.atomic a) := by
  cases a with
  | eq x y => exact ⟨.refl _, .refl _⟩
  | rel r ρ =>
    have h : n.toTranslation.atomic (.rel r ρ) = n.formula (.atom (.rel r ρ)) :=
      relation_rename (n.onRel r) (n.relInputs r) (ρ.mapSorts n.onSort)
    rw [h]
    exact ⟨.refl _, .refl _⟩
  | domain p ρ =>
    have h : n.toTranslation.atomic (.domain p ρ) = n.formula (.atom (.domain p ρ)) :=
      domain_rename (n.onPartial p) (congrArg Arity.inputs (n.partialArity p)) (ρ.mapSorts n.onSort)
    rw [h]
    exact ⟨.refl _, .refl _⟩
  | graph op ρ y =>
    rw [Translation.atomic_graph, Term.graph_eq_graphAt, Term.graphAt_rename]
    exact reindexedOperationGraph (n.operation op) (n.operationArity op).symm
      (ρ.mapSorts n.onSort) (y.mapSorts n.onSort)

/-- For every positive formula, the real replacement translation agrees by
actual derivations with literal typed-name renaming. -/
def formulaComparison (n : SignatureNames K T.signature) :
    {Γ : List K.SortType} → (p : Formula K Γ) →
    Derivation T (n.toTranslation.formula p) (n.formula p) ×
    Derivation T (n.formula p) (n.toTranslation.formula p)
  | _, .atom a => n.atomicComparison a
  | _, .truth => ⟨.refl _, .refl _⟩
  | _, .falsehood => ⟨.refl _, .refl _⟩
  | _, .conj p q =>
    ⟨(n.formulaComparison p).1.andMono (n.formulaComparison q).1,
      (n.formulaComparison p).2.andMono (n.formulaComparison q).2⟩
  | _, .disj p q =>
    ⟨(n.formulaComparison p).1.orMono (n.formulaComparison q).1,
      (n.formulaComparison p).2.orMono (n.formulaComparison q).2⟩
  | _, .ex p => ⟨(n.formulaComparison p).1.existsMono, (n.formulaComparison p).2.existsMono⟩

/-- Retyped total primitives are provably defined at every input tuple. -/
def reindexedTotal (f : T.signature.Total) {a : Arity T.signature.SortType}
    (same : (Operation.total f).arity = a) :
    Derivation T .truth (Term.reindexedApp (.total f) same (fun i => .var i)).defined := by
  cases same
  exact .cut (.graph (.totality f))
    ((reindexedOperationGraph (.total f) rfl (fun i => .there i) .here).2.existsMono)

/-- Retyped quantity primitives are provably defined at every input tuple. -/
def reindexedQuantity (q : T.signature.Quantity) {a : Arity T.signature.SortType}
    (same : (Operation.quantity q).arity = a) :
    Derivation T .truth (Term.reindexedApp (.quantity q) same (fun i => .var i)).defined := by
  cases same
  exact .cut (.graph (.quantityTotality q))
    ((reindexedOperationGraph (.quantity q) rfl (fun i => .there i) .here).2.existsMono)

/-- The actual named partial domain implies definedness of the replacement. -/
def reindexedPartialDefined (p : T.signature.Partial) {a : Arity T.signature.SortType}
    (same : (Operation.partialOp p).arity = a) :
    Derivation T ((Formula.atom (.domain p (fun i => i))).castContext (congrArg Arity.inputs same))
      (Term.reindexedApp (.partialOp p) same (fun i => .var i)).defined := by
  cases same
  exact .cut (.graph (.domainImpliesGraph p))
    ((reindexedOperationGraph (.partialOp p) rfl (fun i => .there i) .here).2.existsMono)

/-- Every defined replacement value lies in the actual named partial domain. -/
def reindexedDefinedPartial (p : T.signature.Partial) {a : Arity T.signature.SortType}
    (same : (Operation.partialOp p).arity = a) :
    Derivation T (Term.reindexedApp (.partialOp p) same (fun i => .var i)).defined
      ((Formula.atom (.domain p (fun i => i))).castContext (congrArg Arity.inputs same)) := by
  cases same
  refine .cut ((reindexedOperationGraph (.partialOp p) rfl (fun i => .there i) .here).1.existsMono) ?_
  exact Derivation.existsElimPlain (.graph (.graphImpliesDomain p))

/-- Every typed primitive-name map is an actual interpretation of the empty-Law
source theory, with all four graph obligations generated from structural rules. -/
def toInterpretation (n : SignatureNames K T.signature) : Interpretation K.emptyTheory T where
  onSort := n.onSort
  translation := n.toTranslation
  total f := reindexedTotal (n.onTotal f) (n.totalArity f).symm
  quantity q := reindexedQuantity (n.onQuantity q) (n.quantityArity q).symm
  partialDefined p := reindexedPartialDefined (n.onPartial p) (n.partialArity p).symm
  definedPartial p := reindexedDefinedPartial (n.onPartial p) (n.partialArity p).symm
  preserves name := PEmpty.elim name

/-- Operation readout keeps the named primitive and the complete original arity. -/
theorem toTranslation_operation (n : SignatureNames K L) (op : Operation K) :
    n.toTranslation.operation op =
      Term.reindexedApp (n.operation op) (n.operationArity op).symm (fun i => .var i) := rfl

/-- Relation readout is the original atom transported to the source input context. -/
theorem toTranslation_relation (n : SignatureNames K L) (r : K.Rel) :
    n.toTranslation.relation r =
      (Formula.atom (.rel (n.onRel r) (fun i => i))).castContext (n.relInputs r).symm := rfl

/-- Domain readout is the original domain atom with the full input context. -/
theorem toTranslation_partialDomain (n : SignatureNames K L) (p : K.Partial) :
    n.toTranslation.partialDomain p =
      (Formula.atom (.domain (n.onPartial p) (fun i => i))).castContext
        (congrArg Arity.inputs (n.partialArity p)).symm := rfl

/-- The actual interpretation uses exactly the original sort map. -/
theorem toInterpretation_onSort (n : SignatureNames K T.signature) :
    (n.toInterpretation (T := T)).onSort = n.onSort := rfl

/-- The actual interpretation retains the named replacement translation. -/
theorem toInterpretation_translation (n : SignatureNames K T.signature) :
    (n.toInterpretation (T := T)).translation = n.toTranslation := rfl

end SignatureNames
end SHIGURE
