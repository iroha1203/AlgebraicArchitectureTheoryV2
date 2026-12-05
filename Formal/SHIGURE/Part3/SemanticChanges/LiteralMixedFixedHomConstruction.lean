import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedQuotientPullback

/-! # Actual fixed-model arrows from the original raw maps

Theorem 7.6 includes every primitive-preserving raw H. Its fixed components
are generated from the whole prescribed reducts and the quotient fixed
triangle, so no additional fixed-carrier certificate is an input here.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The completed raw maps generate the actual identity condition on every prescribed fixed carrier. -/
theorem quotientModelHom_fixes (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    FixedModel.FixesCarriers A ((ClosedFixedTheory.pullback D f).obj B)
      (quotientModelHom f D A B H preserves) := by
  intro k x
  apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D f B (P.names.val.onSort k))).injective
  simp only [Equiv.cast_apply]
  rw [quotientModelHom_apply, completeMaps_fixed]
  simp only [cast_cast]

/-- Theorem 7.6 constructs an original actual FixedHom from any raw H satisfying the existing primitive equations. -/
def toFixedHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B) :=
  FixedModel.Hom.mk (quotientModelHom f D A B H preserves) (quotientModelHom_fixes f D A B H preserves)

/-- Constructor API: the whole underlying original model arrow is retained. -/
theorem toFixedHom_modelHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    (toFixedHom f D A B H preserves).modelHom = quotientModelHom f D A B H preserves := rfl

/-- Every original arrow component reads exactly the completed raw carrier value, including all fixed sorts. -/
theorem toFixedHom_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H))
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier D f B s)
        ((toFixedHom f D A B H preserves).modelHom.hom.onSort s x) = completeMaps f D A B H s x :=
  quotientModelHom_apply f D A B H preserves s x

/-- On each variable sort, the actual FixedHom retains precisely the originally supplied raw H value. -/
theorem toFixedHom_variable (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H))
    (s : VariableSort P) (x : A.model.obj.carrier s.val) :
    cast (ClosedFixedTheory.pullbackObj_carrier D f B s.val)
        ((toFixedHom f D A B H preserves).modelHom.hom.onSort s.val x) = H s x := by
  rw [toFixedHom_apply, completeMaps_variable]

end SHIGURE.SemanticChanges.LiteralMixed
