import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Name the same original fixed model without a new model input

Only original required-Law names acquire their canonical declaration role.
Natural operations, every prescribed rank and every coefficient-algebra value
are unchanged. The finite source is identified with its existing CAN1 naming.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialSupportedTerminals

/-- Canonical names for the original required Laws of an arbitrary fixed
polynomial theory. No finite/degree/rank condition is added to that theory. -/
def requiredPresentation (T : Theory.{u}) : PrimitivePresentation.{u} where
  signature := T.signature
  laws := ⟨T.LawName, T.law, fun _ => .required⟩
  derived _ h := by cases h

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Canonical Law naming has the identical original relation signature. -/
local instance requiredRelationEmpty :
    IsEmpty (requiredPresentation T).theory.signature.Rel :=
  inferInstanceAs (IsEmpty T.signature.Rel)

/-- Canonical Law naming has the identical original partial signature. -/
local instance requiredPartialEmpty :
    IsEmpty (requiredPresentation T).theory.signature.Partial :=
  inferInstanceAs (IsEmpty T.signature.Partial)

/-- The same independent original fixed model satisfies its canonically
named required Laws by the same original Law proofs, on every algebra. -/
def namedModel (A : NaturalModel R T rank) :
    NaturalModel R (requiredPresentation T).theory rank :=
  ⟨A.val, fun K _ _ l => A.property K l.val⟩

/-- The fixed model's complete natural structure, not only coordinates or
its selected state maps, is preserved literally by naming. -/
theorem namedModel_val (A : NaturalModel R T rank) :
    (namedModel A).val = A.val := rfl

/-- A bare original fixed endpoint supplies its named model internally.
Its original sigma-rank family is preserved, including zero ranks. -/
def namedFixed (a : ModelGroupoid (TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))) :
    NaturalModels R (requiredPresentation a.of.base.obj).theory :=
  ⟨a.of.fiber.1, namedModel (T := a.of.base.obj) a.of.fiber.2⟩

section ActualFiniteSource
variable {k : Type u} [CommRing k] [Algebra k R]
  (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R) (v : P.shape.Vertex)

/-- Reuse the original finite source's empty relation family. -/
local instance finiteSourceRel : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- Reuse the original finite source's empty partial-operation family. -/
local instance finiteSourcePartial : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- This naming is exactly the existing CAN1 diagram presentation; no new
presentation or ambient model is substituted for the finite producer. -/
theorem requiredPresentation_diagram :
    requiredPresentation (P.theory v) = diagramPresentation P v := rfl

/-- Actual independent finite vertex models use the existing CAN1 ambient
naming with the same complete structure and original Law proof labels. -/
theorem namedModel_diagramAmbient :
    namedModel (D.models v) = diagramAmbientModel D v := rfl

end ActualFiniteSource
end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
attribute [local instance] requiredRelationEmpty requiredPartialEmpty

/-- Relabel original required leaves with the existing CAN1 recursor;
every original structural/graph/rename node and sequent is preserved. -/
def namedDerivation {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (d : Derivation T p q) :
    Derivation (requiredPresentation T).theory p q :=
  reindexDerivationCore T.law (requiredPresentation T).theory.law
    (fun l => ⟨l, rfl⟩) (fun _ => rfl) d

/-- The same original interpretation acquires canonical required-Law
names at its endpoints, including the arbitrary original fixed theory. -/
def namedInterpretation {S T : Theory.{u}} (I : Interpretation S T) :
    Interpretation (requiredPresentation S).theory (requiredPresentation T).theory where
  onSort := I.onSort
  translation := I.translation
  total op := namedDerivation (I.total op)
  quantity op := namedDerivation (I.quantity op)
  partialDefined op := namedDerivation (I.partialDefined op)
  definedPartial op := namedDerivation (I.definedPartial op)
  preserves l := namedDerivation (I.preserves l.val)

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Canonical naming keeps the same original all-algebra primitive map.
No new state, basis/rank equality or preservation certificate is supplied. -/
def namedPrimitiveChange (I : Interpretation S T)
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {A : NaturalModel R S m} {B : NaturalModel R T n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange (namedInterpretation I) (namedModel A) (namedModel B) :=
  ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- Forward and inverse maps both retain their original complete state
families; this lemma applies independently to each original Iso direction. -/
theorem namedPrimitiveChange_val (I : Interpretation S T)
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {A : NaturalModel R S m} {B : NaturalModel R T n}
    (H : NaturalLinearPrimitiveChange I A B) :
    (namedPrimitiveChange I H).val = H.val := rfl

section ActualFiniteInterpretations
variable {k : Type u} [CommRing k] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {v : P.shape.Vertex} {w : Q.shape.Vertex}

/-- Reuse the actual source finite signature's empty relation family. -/
local instance originalSourceRel : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- Reuse the actual source finite signature's empty partial family. -/
local instance originalSourcePartial : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Reuse the actual target finite signature's empty relation family. -/
local instance originalTargetRel : IsEmpty (Q.theory w).signature.Rel := Q.relationEmpty w
/-- Reuse the actual target finite signature's empty partial family. -/
local instance originalTargetPartial : IsEmpty (Q.theory w).signature.Partial := Q.partialEmpty w

/-- At the finite producer, the general original naming is exactly CAN1's
existing original interpretation, not a second semantic interpretation. -/
theorem namedInterpretation_crossDiagram (I : Interpretation (P.theory v) (Q.theory w)) :
    namedInterpretation I = crossDiagramInterpretation I := rfl

/-- Actual independent finite diagram H values use the same existing CAN1
ambient reader while the general naming also covers arbitrary fixed targets. -/
theorem namedPrimitiveChange_crossDiagram
    (I : Interpretation (P.theory v) (Q.theory w))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models v) (E.models w)) :
    namedPrimitiveChange I H = crossDiagramAmbientChange I D E H := rfl

end ActualFiniteInterpretations
end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
