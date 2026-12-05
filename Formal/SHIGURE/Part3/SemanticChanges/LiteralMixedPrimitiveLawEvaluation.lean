import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedLawEvaluation

/-! # The generated Laws are the original primitive preservation conditions

Each equivalence quantifies over the whole original input space. The partial
value condition quantifies over its entire original domain subtype. Domain
preservation remains a separate forward clause.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The actual total-operation Law is exactly the original translated value condition. -/
theorem totalLaw_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) (n : P.theory.signature.Total) :
    (preservationLawFor f i same (.total n)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.totalArity n).inputs,
        (i.translation.operation (.total n)).Evaluates B.model.obj
          ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.total n xs)) := by
  change (Law.mk _ .truth _).Holds _ ↔ _
  rw [law_holds_iff_original_inputs f D A B H]
  constructor
  · intro holds xs
    exact (operationEquation_holds_iff f D A B H i same (.total n)
      xs (A.model.obj.total n xs) ((A.model.obj.graph_total_iff n xs _).mpr rfl)).mp
        (holds xs True.intro)
  · intro holds xs _
    exact (operationEquation_holds_iff f D A B H i same (.total n)
      xs (A.model.obj.total n xs) ((A.model.obj.graph_total_iff n xs _).mpr rfl)).mpr (holds xs)

/-- The actual relation Law is precisely forward preservation of the original relation. -/
theorem relationLaw_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) (r : P.theory.signature.Rel) :
    (preservationLawFor f i same (.relation r)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.relInputs r),
        xs ∈ A.model.obj.relation r →
          (i.translation.relation r).Holds B.model.obj
            ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort) := by
  change (Law.mk _ _ _).Holds _ ↔ _
  rw [law_holds_iff_original_inputs f D A B H]
  exact forall_congr' fun xs => imp_congr
    (sourceRelationFormula_holds_iff f D A B H r xs)
    (targetFormulaFor_holds_iff f D A B H i same _ (i.translation.relation r) xs)

/-- The actual domain Law is forward preservation of definedness, without reflection. -/
theorem partialDomainLaw_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) (p : P.theory.signature.Partial) :
    (preservationLawFor f i same (.partialDomain p)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.partialArity p).inputs,
        xs ∈ A.model.obj.partialDomain p →
          (i.translation.partialDomain p).Holds B.model.obj
            ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort) := by
  change (Law.mk _ _ _).Holds _ ↔ _
  rw [law_holds_iff_original_inputs f D A B H]
  exact forall_congr' fun xs => imp_congr
    (sourceDomainFormula_holds_iff f D A B H p xs)
    (targetFormulaFor_holds_iff f D A B H i same _ (i.translation.partialDomain p) xs)

/-- The actual partial-value Law is exactly the translated value equation on the full source domain. -/
theorem partialValueLaw_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) (p : P.theory.signature.Partial) :
    (preservationLawFor f i same (.partialValue p)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : A.model.obj.partialDomain p,
        (i.translation.operation (.partialOp p)).Evaluates B.model.obj
          ((xs.val.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.partialValue p xs)) := by
  change (Law.mk _ _ _).Holds _ ↔ _
  rw [law_holds_iff_original_inputs f D A B H]
  constructor
  · intro holds xs
    exact (operationEquation_holds_iff f D A B H i same (.partialOp p) xs.val
      (A.model.obj.partialValue p xs)
      ((A.model.obj.graph_partial_iff p xs.val _).mpr ⟨xs.property, rfl⟩)).mp
        (holds xs.val ((sourceDomainFormula_holds_iff f D A B H p xs.val).mpr xs.property))
  · intro holds xs input
    have member := (sourceDomainFormula_holds_iff f D A B H p xs).mp input
    exact (operationEquation_holds_iff f D A B H i same (.partialOp p) xs
      (A.model.obj.partialValue p ⟨xs, member⟩)
      ((A.model.obj.graph_partial_iff p xs _).mpr ⟨member, rfl⟩)).mpr (holds ⟨xs, member⟩)

/-- The actual quantity Law uses the original declared output sort and every original input. -/
theorem quantityLaw_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) (q : P.theory.signature.Quantity) :
    (preservationLawFor f i same (.quantity q)).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier (P.theory.signature.quantityArity q).inputs,
        (i.translation.operation (.quantity q)).Evaluates B.model.obj
          ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same _ (A.model.obj.quantity q xs)) := by
  change (Law.mk _ .truth _).Holds _ ↔ _
  rw [law_holds_iff_original_inputs f D A B H]
  constructor
  · intro holds xs
    exact (operationEquation_holds_iff f D A B H i same (.quantity q)
      xs (A.model.obj.quantity q xs) ((A.model.obj.graph_quantity_iff q xs _).mpr rfl)).mp
        (holds xs True.intro)
  · intro holds xs _
    exact (operationEquation_holds_iff f D A B H i same (.quantity q)
      xs (A.model.obj.quantity q xs) ((A.model.obj.graph_quantity_iff q xs _).mpr rfl)).mpr (holds xs)

end SHIGURE.SemanticChanges.LiteralMixed
