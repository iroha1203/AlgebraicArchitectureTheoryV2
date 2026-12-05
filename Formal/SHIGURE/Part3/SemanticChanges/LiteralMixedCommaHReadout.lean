import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFunctor

/-! # Original H equations from every actual comma morphism

Theorem 7.6 reconstructs comparisons from arbitrary actual semantic squares.
The original quotient-valued equation, evaluated at each original variable
sort and input, yields precisely the additional unary-symbol preservation.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 comparison API: every actual comma square supplies its original H equation at all variable inputs. -/
theorem commaHom_variable_square (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C')
    (s : VariableSort P) (x : (readSource f D C).model.obj.carrier s.val) :
    readVariableMaps f D C' s ((FixedModel.Hom.modelHom m.left).hom.onSort s.val x) =
      (FixedModel.Hom.modelHom m.right).hom.onSort
        (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val) (readVariableMaps f D C s x) := by
  have square := congrArg
    (fun g : FixedModel.Hom (readSource f D C)
      ((ClosedFixedTheory.pullback D f).obj (readTarget f D C')) =>
      cast (ClosedFixedTheory.pullbackObj_carrier D f (readTarget f D C') s.val)
        (g.modelHom.hom.onSort s.val x)) m.w
  simp only [Functor.id_map, FixedModel.Hom.modelHom_comp, Model.comp_apply] at square
  erw [comparisonStateHom_apply, ClosedFixedTheory.pullback_map_apply, comparisonStateHom_apply] at square
  rw [completeMaps_variable f D (readSource f D C') (readTarget f D C')
      (readVariableMaps f D C') s,
    completeMaps_variable f D (readSource f D C) (readTarget f D C)
      (readVariableMaps f D C) s] at square
  exact square

end SHIGURE.SemanticChanges.LiteralMixed
