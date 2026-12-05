import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNamedEvaluation

/-! # Reading actual named evaluation in the independent original endpoints

The whole reduct equalities transport every original input tuple and output
value. Both sides retain their original partial-term graphs and positive
formulas before preservation is imposed on the raw maps.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- Endpoint API helper: whole structure equality transports primitive graphs with their original inputs and values. -/
private theorem graph_cast_iff {S : Signature.{u}} {U V : Structure S} (same : U = V)
    (op : Operation S) (xs : Assignment V.carrier op.arity.inputs) (y : V.carrier op.arity.output) :
    U.Graph op (xs.map (fun s => cast (congrArg (fun C => C.carrier s) same).symm))
      (cast (congrArg (fun C => C.carrier op.arity.output) same).symm y) ↔ V.Graph op xs y := by
  cases same
  change U.Graph op (xs.map (fun _ => id)) y ↔ U.Graph op xs y
  rw [Assignment.map_id]

/-- Endpoint API helper: whole structure equality transports term evaluation without a definedness premise. -/
private theorem term_cast_iff {S : Signature.{u}} {U V : Structure S} (same : U = V)
    {Γ : List S.SortType} {s : S.SortType} (t : Term S Γ s)
    (xs : Assignment V.carrier Γ) (y : V.carrier s) :
    t.Evaluates U (xs.map (fun s => cast (congrArg (fun C => C.carrier s) same).symm))
      (cast (congrArg (fun C => C.carrier s) same).symm y) ↔ t.Evaluates V xs y := by
  cases same
  change t.Evaluates U (xs.map (fun _ => id)) y ↔ t.Evaluates U xs y
  rw [Assignment.map_id]

/-- Endpoint API helper: whole structure equality transports positive formula satisfaction. -/
private theorem formula_cast_iff {S : Signature.{u}} {U V : Structure S} (same : U = V)
    {Γ : List S.SortType} (p : Formula S Γ) (xs : Assignment V.carrier Γ) :
    p.Holds U (xs.map (fun s => cast (congrArg (fun C => C.carrier s) same).symm)) ↔
      p.Holds V xs := by
  cases same
  change p.Holds U (xs.map (fun _ => id)) ↔ p.Holds U xs
  rw [Assignment.map_id]

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- A named source primitive evaluates exactly its whole original source graph. -/
theorem sourceOperation_evaluates_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (op : Operation P.theory.signature)
    (xs : Assignment A.model.obj.carrier op.arity.inputs) (y : A.model.obj.carrier op.arity.output) :
    ((leftNames P Q f).val.toTranslation.operation op).Evaluates (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (left_carrier D A B _).symm y) ↔ A.model.obj.Graph op xs y := by
  have read := namedOperation_evaluates_iff (leftNames P Q f).val
    (assembleEndpointModel f D A B H) op
    (xs.map (fun s => cast (left_carrier D A B s).symm)) (cast (left_carrier D A B _).symm y)
  exact read.trans (graph_cast_iff (left_reduct f D A B H) op xs y)

/-- A named target term evaluates in exactly the independently supplied target structure. -/
theorem targetTerm_evaluates_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List Q.theory.signature.SortType} {s : Q.theory.signature.SortType}
    (t : Term Q.theory.signature Γ s) (xs : Assignment B.model.obj.carrier Γ)
    (y : B.model.obj.carrier s) :
    ((rightNames P Q f).val.toTranslation.term t).Evaluates (assembleStructure f D A B H)
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs)
      (cast (right_carrier D A B _).symm y) ↔ t.Evaluates B.model.obj xs y := by
  have read := namedTerm_evaluates_iff (rightNames P Q f).val
    (assembleEndpointModel f D A B H) t
    (xs.map (fun s => cast (right_carrier D A B s).symm)) (cast (right_carrier D A B _).symm y)
  exact read.trans (term_cast_iff (right_reduct f D A B H) t xs y)

/-- The source input formula is tested on the complete original source tuple. -/
theorem sourceFormula_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List P.theory.signature.SortType} (p : Formula P.theory.signature Γ)
    (xs : Assignment A.model.obj.carrier Γ) :
    ((leftNames P Q f).val.formula p).Holds (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ↔ p.Holds A.model.obj xs :=
  ((leftNames P Q f).val.restrict_formula_iff _ p
    (xs.map (fun s => cast (left_carrier D A B s).symm))).symm.trans
      (formula_cast_iff (left_reduct f D A B H) p xs)

/-- A renamed target formula retains its truth in the independent target model. -/
theorem targetFormula_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    {Γ : List Q.theory.signature.SortType} (p : Formula Q.theory.signature Γ)
    (xs : Assignment B.model.obj.carrier Γ) :
    ((rightNames P Q f).val.formula p).Holds (assembleStructure f D A B H)
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs) ↔ p.Holds B.model.obj xs :=
  ((rightNames P Q f).val.restrict_formula_iff _ p
    (xs.map (fun s => cast (right_carrier D A B s).symm))).symm.trans
      (formula_cast_iff (right_reduct f D A B H) p xs)

end SHIGURE.SemanticChanges.LiteralMixed
