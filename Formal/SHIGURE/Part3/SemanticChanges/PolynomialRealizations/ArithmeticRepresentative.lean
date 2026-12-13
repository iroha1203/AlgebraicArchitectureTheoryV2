import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticOrderedInputs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTotalValue

/-! # The same replacements before and after selecting declarations -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open DeclarationContext Selected SemanticChanges

/-- The induced theory has the original relation names. -/
theorem theoryRel (P : PrimitivePresentation.{u}) [IsEmpty P.signature.Rel] :
    IsEmpty P.theory.signature.Rel := inferInstanceAs (IsEmpty P.signature.Rel)

/-- The induced theory has the original partial operation names. -/
theorem theoryPartial (P : PrimitivePresentation.{u}) [IsEmpty P.signature.Partial] :
    IsEmpty P.theory.signature.Partial := inferInstanceAs (IsEmpty P.signature.Partial)

attribute [local instance] theoryRel theoryPartial

variable {k : Type u} {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {V : DeclarationContext Q} {I : Interpretation P.theory Q.theory}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] [IsEmpty Q.signature.Partial]
  {A : Structure Q.signature} {B : Structure (signature V)}
  {M : CarrierArithmetic k A} {N : CarrierArithmetic k B}
  {e : CarrierEquiv V A.carrier B.carrier}
  (m : Matches M N e) (h : SetTheory.RepresentativeSupported I U V)

include m

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial] in
/-- The same original operation term evaluates at the same ordered arguments.
The equality of lists only carries the input positions across the restriction. -/
theorem Matches.operation (op : Operation P.signature)
    (keep : Declaration.ofOperation op ∈ U.declarations)
    (x : Assignment (fun s => A.carrier (I.onSort s)) op.arity.inputs) :
    e _ (h.sorts _ (operationOutput op keep))
        ((I.translation.operation op).totalValue A (x.mapSorts I.onSort)) =
      (h.operation op keep).totalValue B
        ((selectAssignment (reindex h e) (operationInputs op keep) x).mapSorts h.onSort) := by
  rw [m.totalValue _ (h.mapSortsSupported (operationInputs op keep)) _
    (h.operationReferences op keep), ← h.operation_recover op keep, cast_value,
    assignment_map]

/-- Every restricted primitive operation agrees after both pullbacks. -/
theorem Matches.representative :
    Matches (U := U) (rawArithmetic I M) (rawArithmetic h.restrictedInterpretation N)
      (reindex h e) where
  total f hf := m.operation h (.total f) (Declaration.ofOperation_total_mem f hf)
  quantity q hq := m.operation h (.quantity q) (Declaration.ofOperation_quantity_mem q hq)
  zero s hs := m.zero _ (h.sorts s hs)
  add s hs := m.add _ (h.sorts s hs)
  scale s hs := m.scale _ (h.sorts s hs)

end SHIGURE.PolynomialRealizations.ArithmeticSupport
