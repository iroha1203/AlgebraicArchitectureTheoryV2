import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback

/-! # Whole fixed endpoint and raw-map recovery after assembly

Theorem 7.6 recovers the original independent fixed models, not only their
carrier sets. Their whole equalities also identify the types of the entire
read raw-map family, without selecting elements or using map injectivity.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Fixed-model recovery helper: the fixed reduct proof contributes no additional object data. -/
private theorem fixedModel_ext {T : Theory.{u}} {S : Signature.{u}}
    {n : Subsignature S T.signature} {D : Structure S} {A B : FixedModel T n D}
    (same : A.model = B.model) : A = B := by
  cases A
  cases B
  cases same
  rfl

/-- Reading the assembled source recovers the entire original fixed model. -/
theorem readSource_assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    readSource f D (assembleComparisonFixedModel f D A B H preserves) = A := by
  apply fixedModel_ext
  exact assembleComparisonModel_left f D A B H preserves

/-- Reading the assembled target recovers the independently supplied whole fixed model. -/
theorem readTarget_assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    readTarget f D (assembleComparisonFixedModel f D A B H preserves) = B := by
  apply fixedModel_ext
  exact assembleComparisonModel_right f D A B H preserves

/-- Raw-family recovery helper: whole endpoint equalities and all original values determine a dependent family. -/
private theorem variableMaps_heq_of_readback (f : P ⟶ Q) (D : Structure K)
    (A' A : P.fixedModels D) (B' B : Q.fixedModels D) (source : A' = A) (target : B' = B)
    (H' : VariableMaps f D A' B') (H : VariableMaps f D A B)
    (values : ∀ (s : VariableSort P) (x : A.model.obj.carrier s.val),
      cast (congrArg (fun V : Q.fixedModels D =>
          V.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val)) target)
        (H' s (cast (congrArg (fun V : P.fixedModels D => V.model.obj.carrier s.val) source).symm x)) =
          H s x) : HEq H' H := by
  cases source
  cases target
  apply heq_of_eq
  funext s x
  simpa only [cast_eq] using values s x

/-- The entire original raw-map family is recovered, with its endpoint types identified by the whole readback equalities. -/
theorem readVariableMaps_assemble_heq (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    HEq (readVariableMaps f D (assembleComparisonFixedModel f D A B H preserves)) H := by
  apply variableMaps_heq_of_readback f D _ A _ B
    (readSource_assemble f D A B H preserves) (readTarget_assemble f D A B H preserves)
  intro s x
  exact readVariableMaps_assemble f D A B H preserves s x

end SHIGURE.SemanticChanges.LiteralMixed
