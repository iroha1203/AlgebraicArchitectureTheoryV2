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
