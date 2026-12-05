import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedRepresentatives
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCarriers
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps

/-! # All original carrier maps from the independent mixed data

Construction 7.5 completes the source-variable raw functions by identity on
the prescribed fixed structure. Every equality used in that identity comes
from the two original fixed reducts and the fixed-theory triangle.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The full original fixed carrier identification, including the quotient arrow's target sort. -/
theorem fixedCarrierEquality (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (k : K.SortType) :
    A.model.obj.carrier (P.names.val.onSort k) =
      B.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) (P.names.val.onSort k)) :=
  (A.carrier_eq k).trans ((B.carrier_eq k).symm.trans
    (congrArg B.model.obj.carrier (ClosedFixedTheory.Hom.sortMap_fixed f k).symm))

/-- Complete arbitrary source-variable functions by the prescribed fixed identity casts. -/
def completeMaps (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (s : P.theory.signature.SortType) → A.model.obj.carrier s →
      B.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s) := by
  classical
  intro s x
  exact if fixed : s ∈ Set.range P.names.val.onSort then
    let k := Classical.choose fixed
    let same := Classical.choose_spec fixed
    cast ((congrArg A.model.obj.carrier same.symm).trans
      ((fixedCarrierEquality f D A B k).trans
        (congrArg (fun t => B.model.obj.carrier
          (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) t)) same))) x
  else H ⟨s, fixed⟩ x

/-- At every source-variable sort, completion returns exactly the original raw function. -/
theorem completeMaps_variable (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (s : VariableSort P) (x : A.model.obj.carrier s.val) :
    completeMaps f D A B H s.val x = H s x := by
  simp only [completeMaps, dif_neg s.property]

/-- At each fixed sort, completion is exactly the original full fixed-carrier cast. -/
theorem completeMaps_fixed (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (k : K.SortType) (x : A.model.obj.carrier (P.names.val.onSort k)) :
    completeMaps f D A B H (P.names.val.onSort k) x =
      cast (fixedCarrierEquality f D A B k) x := by
  classical
  have fixed : P.names.val.onSort k ∈ Set.range P.names.val.onSort := Set.mem_range_self k
  simp only [completeMaps, dif_pos fixed]

/-- The completed family on the actual chosen interpretation's original sort map. -/
def completeH (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    CarrierMaps (representative f) A.model B.model :=
  fun s x => cast (congrArg B.model.obj.carrier (congrFun (representative_onSort f) s).symm)
    (completeMaps f D A B H s x)

/-- Reading the representative-indexed family in the original quotient target carrier recovers completion. -/
theorem completeH_readout (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (congrArg B.model.obj.carrier (congrFun (representative_onSort f) s))
      (completeH f D A B H s x) = completeMaps f D A B H s x := by
  simp only [completeH, cast_cast, cast_eq]

end SHIGURE.SemanticChanges.LiteralMixed
