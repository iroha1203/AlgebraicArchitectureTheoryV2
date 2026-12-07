import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialPrimitiveRecordQuotes
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramMatrixComparisons

/-! # Actual Hpoly rules for whole finite diagrams

Each vertex uses its existing full primitive-polynomial grammar. Every matrix
entry, retained parameter and inverse-unit entry is supplied by an individual
scalar constant rule. A finite final rule assembles those inputs into CAN-0's
original CandidateDiagram and tests the original full residual conditions.

## Implementation notes

The assembly parameter is PUnit. Whole records and completed equivalences are
not primitive parameters. Full vertex polynomials are retained until the final
bound test; bounded coefficient readout follows only after that test. The
finite enumeration includes every original generator matrix entry and never
enumerates all arrows in the presented category.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges

open MvPolynomial PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- All independent scalar positions of whole-diagram assembly. -/
abbrev DiagramScalarSlot :=
  (Σ e : P.shape.Edge, Σ s : (P.signature e.1).SortType,
    Fin (P.rank e.2.1 ((P.interpretation e).onSort s)) × Fin (P.rank e.1 s)) ⊕
      ((Σ p : P.Parameter, Fin (P.rank (P.parameterVertex p) (P.parameterSort p))) ⊕ P.UnitName)

/-- Each vertex contributes its complete original coefficient structure
once; all remaining scalar entries have distinct typed positions. -/
abbrev DiagramAssemblySlot := P.shape.Vertex ⊕ DiagramScalarSlot P

/-- The assembly input is finite from the original finite presentation. -/
instance diagramAssemblySlotFinite : Finite (DiagramAssemblySlot P) := by
  unfold DiagramAssemblySlot DiagramScalarSlot
  infer_instance

/-- Original vertex grammar types and a separate scalar type. -/
abbrev DiagramLeafType : Type u :=
  (Σ v : P.shape.Vertex, Option (PrimitiveOutputSlot (P.signature v) (P.rank v))) ⊕ PUnit.{u + 1}

/-- Whole diagrams and the unchanged vertex grammar occupy separate types. -/
abbrev DiagramRuleType : Type u := Option (DiagramLeafType P)

/-- The original vertex rules, scalar constants, and final whole assembly. -/
inductive DiagramRule
  | vertex (v : P.shape.Vertex) (rule : PrimitiveRecordRule (sig := P.signature v) (rank := P.rank v))
  | scalar
  | assemble

/-- The input type at each original whole-assembly position. -/
def diagramAssemblyType : DiagramAssemblySlot P → DiagramRuleType P
  | .inl v => some (.inl ⟨v, none⟩)
  | .inr _ => some (.inr PUnit.unit)

/-- Finite enumeration retains all the original dependent input positions. -/
def diagramAssemblyEnumeration :
    DiagramAssemblySlot P ≃ Fin (Nat.card (DiagramAssemblySlot P)) := Finite.equivFin _

/-- Actual finite Hpoly shape; vertex rules retain their original arities. -/
def diagramRuleShape : RuleShape.{u} where
  TypeName := DiagramRuleType P
  outputType := none
  Rule := DiagramRule P
  arity
    | .vertex v r => (primitiveRecordShape (sig := P.signature v) (rank := P.rank v)).arity r
    | .scalar => 0
    | .assemble => Nat.card (DiagramAssemblySlot P)
  inputType
    | .vertex v r, j => some (.inl ⟨v,
        (primitiveRecordShape (sig := P.signature v) (rank := P.rank v)).inputType r j⟩)
    | .scalar, j => Fin.elim0 j
    | .assemble, j => diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j)
  resultType
    | .vertex v r => some (.inl ⟨v,
        (primitiveRecordShape (sig := P.signature v) (rank := P.rank v)).resultType r⟩)
    | .scalar => some (.inr PUnit.unit)
    | .assemble => none

variable (R : Type u) [CommRing R] [Algebra k R]

/-- Every intermediate value is an existing vertex polynomial/record or
one scalar; the final value is the original whole coefficient candidate. -/
def diagramRuleData : DiagramRuleType P → Type u
  | some (.inl ⟨v, t⟩) => primitiveRecordData (sig := P.signature v) (rank := P.rank v) R t
  | some (.inr _) => R
  | none => CandidateDiagram P R

/-- Reindex a whole finite input tuple without losing dependent vertex types. -/
def diagramAssemblyInputsEquiv :
    ((s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) ≃
      ((j : Fin (Nat.card (DiagramAssemblySlot P))) →
        diagramRuleData P R (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j))) :=
  Equiv.piCongrLeft' (fun s => diagramRuleData P R (diagramAssemblyType P s))
    (diagramAssemblyEnumeration P)

variable {R}

/-- Read every bounded monomial from the full supplied vertex polynomial.
Definedness below checks the full bound before using this readout. -/
def diagramAssemblyRaw
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    P.RawData R where
  coefficients v
    | .inl ⟨f, j, ν⟩ => coeff ν.val ((x (.inl v)).total f j)
    | .inr ⟨q, j, ν⟩ => coeff ν.val ((x (.inl v)).quantity q j)
  matrices e s i j := x (.inr (.inl ⟨e, s, i, j⟩))
  parameters p j := x (.inr (.inr (.inl ⟨p, j⟩)))

/-- The original scalar inverse positions, with no additional witness choice. -/
def diagramAssemblyInverse
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    P.UnitName → R := fun i => x (.inr (.inr (.inr i)))

/-- The final rule's explicit original domain: full degree bounds, every
Law/preservation/path residual, actual fixed data, extra equations and units. -/
structure DiagramAssemblyDefined
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) : Prop where
  bounds : ∀ v, (x (.inl v)).HasDegreeBounds (P.degree v)
  laws : ∀ v l j ν,
    coeff ν ((P.equation v l).residual ((diagramAssemblyRaw P x).vertex v) j) = 0
  total : ∀ e f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
    ((diagramAssemblyRaw P x).vertex e.1) ((diagramAssemblyRaw P x).vertex e.2.1)
      ((diagramAssemblyRaw P x).matrices e) f j) = 0
  quantity : ∀ e q j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
    ((diagramAssemblyRaw P x).vertex e.1) ((diagramAssemblyRaw P x).vertex e.2.1)
      ((diagramAssemblyRaw P x).matrices e) q j) = 0
  shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
    ((diagramAssemblyRaw P x).matrices e)
  relations : ∀ r s i j,
    diagramPathMatrix P (diagramAssemblyRaw P x).matrices (P.shape.left r) s i j =
      diagramPathMatrix P (diagramAssemblyRaw P x).matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j
  fixed : ∀ f, FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
    ((diagramAssemblyRaw P x).vertex (P.fixedVertex f))
      ((P.fixedData f).baseChange (algebraMap k R))
  equations : ∀ i, aeval (diagramAssemblyRaw P x).coordinates (P.extraEquation i) = 0
  unitEquation : ∀ i, diagramAssemblyInverse P x i *
    aeval (diagramAssemblyRaw P x).coordinates (P.unitValue i) = 1

/-- The original full domain equations construct the actual coefficient
candidate. There is no completed candidate among the rule parameters. -/
def diagramAssemblyCandidate
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (h : DiagramAssemblyDefined P x) : CandidateDiagram P R where
  data := diagramAssemblyRaw P x
  laws := h.laws
  total := h.total
  quantity := h.quantity
  shared := h.shared
  relations := h.relations
  fixed := h.fixed
  equations := h.equations
  unitInverse := diagramAssemblyInverse P x
  unitEquation := h.unitEquation

variable (R)

/-- The original parameters of the retained vertex grammar and individual
scalar constants; whole assembly has just the unique PUnit parameter. -/
def diagramRuleParameter : DiagramRule P → Type u
  | .vertex v r => (primitiveRecordRules (sig := P.signature v) (rank := P.rank v)
      R (P.degree v) (P.equation v)).Parameter r
  | .scalar => R
  | .assemble => PUnit

/-- Actual Hpoly RuleData for all original whole candidates. Vertex
arithmetic delegates to the completed primitive-record implementation. -/
def wholeDiagramRules : RuleData (diagramRuleShape P) where
  Data := diagramRuleData P R
  Parameter := diagramRuleParameter P R
  domain
    | .vertex v r => {x | (x.1, fun j => x.2 j) ∈
        (primitiveRecordRules (sig := P.signature v) (rank := P.rank v)
          R (P.degree v) (P.equation v)).domain r}
    | .scalar => Set.univ
    | .assemble => {x | DiagramAssemblyDefined P ((diagramAssemblyInputsEquiv P R).symm x.2)}
  interpret
    | .vertex v r, x => (primitiveRecordRules (sig := P.signature v) (rank := P.rank v)
        R (P.degree v) (P.equation v)).interpret r ⟨(x.val.1, fun j => x.val.2 j), x.property⟩
    | .scalar, x => x.val.1
    | .assemble, x => diagramAssemblyCandidate P
        ((diagramAssemblyInputsEquiv P R).symm x.val.2) x.property

end SHIGURE.ConstrainedChanges
