import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHTermEvaluation

/-! # The actual H substitution at every original input position

Arbitrary raw H produces a value at every input position. This establishes
definedness of the generated substitution without imposing preservation on H
or definedness on any subsequently translated partial term.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The whole translated mixed input tuple reads the original independent H value at each position. -/
def mappedInput (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List P.theory.signature.SortType} (xs : Assignment A.model.obj.carrier Γ) :
    Assignment (carrier D A B)
      (Γ.map (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))) :=
  ⟨Var.reindex (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))
    (fun {s} v => cast (right_carrier D A B _).symm (completeMaps f D A B H s (xs v)))⟩

/-- Reading an original retyped position gives exactly that raw completed H component. -/
theorem mappedInput_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List P.theory.signature.SortType} (xs : Assignment A.model.obj.carrier Γ)
    {s : P.theory.signature.SortType} (v : Var Γ s) :
    mappedInput f D A B H xs
      (v.mapSorts (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))) =
        cast (right_carrier D A B _).symm (completeMaps f D A B H s (xs v)) :=
  Var.reindex_mapSorts _ _ v

/-- The actual generated substitution evaluates on every whole original input tuple. -/
theorem hSubstitution_evaluatesAt (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List P.theory.signature.SortType} (xs : Assignment A.model.obj.carrier Γ) :
    (hSubstitution f Γ).EvaluatesAt (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) (mappedInput f D A B H xs) := by
  refine @Var.forall_mapSorts P.theory.signature.SortType (SortName P Q) Γ
    (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))
    (fun {_} v => ((hSubstitution f Γ) v).Evaluates (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) (mappedInput f D A B H xs v)) ?_
  intro s v
  rw [hSubstitution_apply, mappedInput_apply]
  apply applyH_evaluates
  exact (Term.evaluates_var_iff _ _ _ _).mpr
    (writeAssignment_apply (leftSort P Q) (left_carrier D A B) xs v)

/-- Every H-substitution input is defined even when later translated partial terms are not. -/
theorem hSubstitution_input_defined (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List P.theory.signature.SortType} (xs : Assignment A.model.obj.carrier Γ) :
    writeAssignment (leftSort P Q) (left_carrier D A B) xs ∈
      (hSubstitution f Γ).domain (assembleStructure f D A B H) := by
  intro s v
  exact ⟨_, hSubstitution_evaluatesAt f D A B H xs v⟩

end SHIGURE.SemanticChanges.LiteralMixed
