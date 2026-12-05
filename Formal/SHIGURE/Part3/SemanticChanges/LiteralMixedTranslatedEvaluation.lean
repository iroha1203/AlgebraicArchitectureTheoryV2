import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedInputTransport
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointEvaluation

/-! # Evaluation of the actual translated and substituted target syntax

Every readout is on the independently given target model and the completed
raw input maps. Neither preservation nor additional partial definedness is
assumed. The input-position and result-carrier transports are kept separate.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- Translated-term API helper: context equality transports evaluation by pulling every original variable position. -/
private theorem term_evaluates_castContext
    {S : Signature.{u}} {Γ Δ : List S.SortType} {s : S.SortType}
    (same : Γ = Δ) (t : Term S Γ s) (M : Structure S)
    (xs : Assignment M.carrier Δ) (y : M.carrier s) :
    (t.castContext same).Evaluates M xs y ↔
      t.Evaluates M (xs.pull (Renaming.castContext same)) y := by
  cases same
  rfl

/-- Translated-result API helper: the original carrier equality commutes with a result-sort equality. -/
private theorem result_carrier_cast {T U : Type u} {Y : T → Type u} {Z : U → Type u}
    (g : T → U) (carriers : ∀ t, Z (g t) = Y t)
    {a b : T} (same : a = b) (y : Y b) :
    cast (congrArg Z (congrArg g same))
      (cast (carriers a).symm (cast (congrArg Y same.symm) y)) =
        cast (carriers b).symm y := by
  cases same
  simp only [cast_eq]

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The actual substituted target formula holds exactly on the original target at the original H inputs. -/
theorem targetFormulaFor_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType)
    (p : Formula Q.theory.signature (Γ.map i.onSort)) (xs : Assignment A.model.obj.carrier Γ) :
    (targetFormulaFor f i same Γ p).Holds (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ↔
        p.Holds B.model.obj ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort) := by
  unfold targetFormulaFor
  rw [Formula.holds_substitute_of_evaluatesAt _ _ _ _ _ (hSubstitution_evaluatesAt f D A B H xs)]
  rw [Formula.holds_castContext]
  erw [mappedInput_pull f D A B H i same xs]
  exact targetFormula_holds_iff f D A B H p _

/-- The actual substituted target term retains both its original value graph and its original target value. -/
theorem targetTermFor_evaluates_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType) (s : P.theory.signature.SortType)
    (t : Term Q.theory.signature (Γ.map i.onSort) (i.onSort s))
    (xs : Assignment A.model.obj.carrier Γ)
    (y : B.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)) :
    (targetTermFor f i same Γ s t).Evaluates (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (right_carrier D A B _).symm y) ↔
        t.Evaluates B.model.obj ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (cast (congrArg B.model.obj.carrier (congrFun (interpretation_onSort f i same) s).symm) y) := by
  unfold targetTermFor
  rw [Term.evaluates_substitute_of_evaluatesAt _ _ _ _ _ _ (hSubstitution_evaluatesAt f D A B H xs)]
  unfold translatedTermFor
  have output := result_carrier_cast (rightSort P Q) (right_carrier D A B)
    (congrFun (interpretation_onSort f i same) s) y
  rw [← output, castResult_evaluates, term_evaluates_castContext]
  erw [mappedInput_pull f D A B H i same xs]
  exact targetTerm_evaluates_iff f D A B H t _ _

/-- For each primitive the translated value is exactly the original replacement value at H inputs. -/
theorem targetOperationTermFor_evaluates_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (op : Operation P.theory.signature) (xs : Assignment A.model.obj.carrier op.arity.inputs)
    (y : A.model.obj.carrier op.arity.output) :
    (targetOperationTermFor f i same op).Evaluates (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (right_carrier D A B _).symm (completeMaps f D A B H op.arity.output y)) ↔
        (i.translation.operation op).Evaluates B.model.obj
          ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same op.arity.output y) :=
  targetTermFor_evaluates_iff f D A B H i same op.arity.inputs op.arity.output
    (i.translation.operation op) xs _

end SHIGURE.SemanticChanges.LiteralMixed
