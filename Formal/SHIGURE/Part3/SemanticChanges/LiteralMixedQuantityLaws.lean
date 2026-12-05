import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPrimitiveLawEvaluation
import Formal.SHIGURE.Part1.WrittenCoefficientEquation

/-! # Written quantity declarations and their actual preservation Laws

The quantity declarations used by written coefficient equations retain the
original operation and arity. A total declaration uses the quantity Law; a
partial declaration uses both its source-domain and partial-value Laws.
All endpoint carriers and declared output sorts remain arbitrary.

## Implementation notes

The existing declaration type selects the existing generated Laws. An optional
domain Law records that total declarations have no definedness obligation;
partial declarations retain the original forward source-domain clause.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Written-declaration API: a total quantity names the original quantity operation. -/
theorem quantityDeclaration_total_operation (q : P.theory.signature.Quantity) :
    (Quantities.QuantityDeclaration.total (sig := P.theory.signature) q).operation = Operation.quantity q := rfl

/-- Written-declaration API: a partial quantity names the original partial operation. -/
theorem quantityDeclaration_partialOp_operation (p : P.theory.signature.Partial) :
    (Quantities.QuantityDeclaration.partialOp (sig := P.theory.signature) p).operation = Operation.partialOp p := rfl

/-- Written-declaration API: total inputs and output are the whole original quantity arity. -/
theorem quantityDeclaration_total_arity (q : P.theory.signature.Quantity) :
    (Quantities.QuantityDeclaration.total (sig := P.theory.signature) q).operation.arity =
      P.theory.signature.quantityArity q := rfl

/-- Written-declaration API: partial inputs and output are the whole original partial arity. -/
theorem quantityDeclaration_partialOp_arity (p : P.theory.signature.Partial) :
    (Quantities.QuantityDeclaration.partialOp (sig := P.theory.signature) p).operation.arity =
      P.theory.signature.partialArity p := rfl

/-- Construction 7.5 API: select the actual value Law of a written quantity declaration. -/
def quantityDeclarationValueLaw (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    Quantities.QuantityDeclaration P.theory.signature → Law (signature P Q f)
  | .total q => preservationLawFor f i same (.quantity q)
  | .partialOp p => preservationLawFor f i same (.partialValue p)

/-- Construction 7.5 API: a partial quantity additionally requires its actual domain Law. -/
def quantityDeclarationDomainLaw (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    Quantities.QuantityDeclaration P.theory.signature → Option (Law (signature P Q f))
  | .total _ => none
  | .partialOp p => some (preservationLawFor f i same (.partialDomain p))

/-- Value-Law normalization API for the total constructor. -/
theorem quantityDeclarationValueLaw_total (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (q : P.theory.signature.Quantity) :
    quantityDeclarationValueLaw f i same (.total q) = preservationLawFor f i same (.quantity q) := rfl

/-- Value-Law normalization API for the partial constructor. -/
theorem quantityDeclarationValueLaw_partialOp (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    quantityDeclarationValueLaw f i same (.partialOp p) = preservationLawFor f i same (.partialValue p) := rfl

/-- Domain-Law normalization API: a total declaration has no partial-domain clause. -/
theorem quantityDeclarationDomainLaw_total (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (q : P.theory.signature.Quantity) :
    quantityDeclarationDomainLaw f i same (.total q) = none := rfl

/-- Domain-Law normalization API: a partial declaration retains the generated domain clause. -/
theorem quantityDeclarationDomainLaw_partialOp (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    quantityDeclarationDomainLaw f i same (.partialOp p) =
      some (preservationLawFor f i same (.partialDomain p)) := rfl

/-- Partial-declaration API: the value Law retains the original source-domain antecedent. -/
theorem quantityDeclarationValueLaw_partialOp_input (f : P ⟶ Q)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    (quantityDeclarationValueLaw f i same (.partialOp p)).input = sourceDomainFormula f p :=
  preservationLawFor_partialValue_input f i same p

/-- Total-declaration satisfaction API, on every original input and its declared output sort. -/
theorem quantityDeclarationValueLaw_total_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (q : P.theory.signature.Quantity) :
    (quantityDeclarationValueLaw f i same (.total q)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.quantityArity q).inputs,
        (i.translation.operation (.quantity q)).Evaluates B.model.obj
          ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.quantity q xs)) :=
  quantityLaw_holds_iff f D A B H i same q

/-- Partial-declaration value API, on the entire original source-domain subtype. -/
theorem quantityDeclarationValueLaw_partialOp_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    (quantityDeclarationValueLaw f i same (.partialOp p)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : A.model.obj.partialDomain p,
        (i.translation.operation (.partialOp p)).Evaluates B.model.obj
          ((xs.val.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.partialValue p xs)) :=
  partialValueLaw_holds_iff f D A B H i same p

/-- Partial-declaration domain API: every selected domain Law expresses forward definedness. -/
theorem quantityDeclarationDomainLaw_partialOp_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    (∀ law, quantityDeclarationDomainLaw f i same (.partialOp p) = some law →
      law.Holds (assembleStructure f D A B H)) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.partialArity p).inputs,
        xs ∈ A.model.obj.partialDomain p →
          (i.translation.partialDomain p).Holds B.model.obj
            ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort) := by
  constructor
  · intro holds
    exact (partialDomainLaw_holds_iff f D A B H i same p).mp (holds _ rfl)
  · intro holds law selected
    have sameLaw : preservationLawFor f i same (.partialDomain p) = law :=
      Option.some.inj selected
    rw [← sameLaw]
    exact (partialDomainLaw_holds_iff f D A B H i same p).mpr holds

/-- Construction 7.5 for written partial quantities requires both domain and value preservation.
The original fixed data, endpoints, raw maps and compatible interpretation are arbitrary inputs. -/
theorem quantityDeclaration_partialOp_laws_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    ((∀ law, quantityDeclarationDomainLaw f i same (.partialOp p) = some law →
        law.Holds (assembleStructure f D A B H)) ∧
      (quantityDeclarationValueLaw f i same (.partialOp p)).Holds (assembleStructure f D A B H)) ↔
      (∀ xs : Assignment A.model.obj.carrier (P.theory.signature.partialArity p).inputs,
        xs ∈ A.model.obj.partialDomain p →
          (i.translation.partialDomain p).Holds B.model.obj
            ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)) ∧
      (∀ xs : A.model.obj.partialDomain p,
        (i.translation.operation (.partialOp p)).Evaluates B.model.obj
          ((xs.val.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.partialValue p xs))) :=
  and_congr (quantityDeclarationDomainLaw_partialOp_holds_iff f D A B H i same p)
    (quantityDeclarationValueLaw_partialOp_holds_iff f D A B H i same p)

end SHIGURE.SemanticChanges.LiteralMixed
