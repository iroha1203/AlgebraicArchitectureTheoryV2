import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHTerms

/-! # Actual translated target syntax applied to the mixed H inputs

These low-level constructors accept any actual representative of the original
quotient arrow. The representative equation identifies its sort map, while
the term and positive-formula ASTs retain its original translation.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Every representative has precisely the original quotient sort map. -/
theorem interpretation_onSort (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    i.onSort = Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) :=
  (Theory.sortMap_ofInterpretation i).symm.trans (congrArg Theory.sortMap same)

/-- The complete translated input context has the original quotient's positions and target sorts. -/
theorem translatedContext_eq (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType) :
    (Γ.map i.onSort).map (rightSort P Q) =
      Γ.map (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)) := by
  rw [List.map_map, interpretation_onSort f i same]
  rfl

/-- Embed a translated target term, retaining its result sort and complete original input context. -/
def translatedTermFor (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType) (s : P.theory.signature.SortType)
    (t : Term Q.theory.signature (Γ.map i.onSort) (i.onSort s)) :
    Term (signature P Q f)
      (Γ.map (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)))
      (rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)) :=
  castResult (congrArg (rightSort P Q) (congrFun (interpretation_onSort f i same) s))
    (((rightNames P Q f).val.toTranslation.term t).castContext (translatedContext_eq f i same Γ))

/-- The actual translated term evaluated after inserting H at every source input position. -/
def targetTermFor (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType) (s : P.theory.signature.SortType)
    (t : Term Q.theory.signature (Γ.map i.onSort) (i.onSort s)) :
    Term (signature P Q f) (Γ.map (leftSort P Q))
      (rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)) :=
  (translatedTermFor f i same Γ s t).substitute (hSubstitution f Γ)

/-- Embed and simultaneously substitute an actual translated positive target formula. -/
def targetFormulaFor (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (Γ : List P.theory.signature.SortType)
    (p : Formula Q.theory.signature (Γ.map i.onSort)) :
    Formula (signature P Q f) (Γ.map (leftSort P Q)) :=
  (((rightNames P Q f).val.formula p).castContext (translatedContext_eq f i same Γ)).substitute
    (hSubstitution f Γ)

/-- The source side of an original primitive uses the actual existing typed-name translation. -/
def sourceOperationTerm (f : P ⟶ Q) (op : Operation P.theory.signature) :
    Term (signature P Q f) (op.arity.inputs.map (leftSort P Q)) (leftSort P Q op.arity.output) :=
  (leftNames P Q f).val.toTranslation.operation op

/-- The translated side retains the original raw replacement for the primitive. -/
def targetOperationTermFor (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (op : Operation P.theory.signature) :
    Term (signature P Q f) (op.arity.inputs.map (leftSort P Q))
      (rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) op.arity.output)) :=
  targetTermFor f i same op.arity.inputs op.arity.output (i.translation.operation op)

end SHIGURE.SemanticChanges.LiteralMixed
