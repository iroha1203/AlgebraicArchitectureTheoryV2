import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairAssembly

/-! # Whole comparison-arrow recovery in both directions

Theorem 7.6 retains both independently supplied original endpoint maps.
Their whole equality determines every mixed arrow, including its shared
components, so all actual comma arrows and all mixed arrows are recovered.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 source API: assembling any semantic square returns its original whole source FixedHom. -/
theorem readSourceMap_assembleCommaHom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C') :
    readSourceMap f D (assembleCommaHom f D m) = m.left := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  rw [readSourceMap_apply, assembleCommaHom_apply, mixedPairOnSort_left]

/-- Theorem 7.6 target API: the whole independent target FixedHom is also returned unchanged. -/
theorem readTargetMap_assembleCommaHom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C') :
    readTargetMap f D (assembleCommaHom f D m) = m.right := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  rw [readTargetMap_apply, assembleCommaHom_apply, mixedPairOnSort_right]

/-- Theorem 7.6: every original whole semantic comma morphism survives assembly and readback. -/
theorem comparisonFunctor_map_assembleCommaHom (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C') :
    (comparisonFunctor f D).map (assembleCommaHom f D m) = m := by
  apply Comma.hom_ext
  · exact readSourceMap_assembleCommaHom f D m
  · exact readTargetMap_assembleCommaHom f D m

/-- Theorem 7.6: every original actual mixed arrow survives whole readback and assembly. -/
theorem assembleCommaHom_comparisonFunctor_map (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : FixedModel.Hom C C') :
    assembleCommaHom f D ((comparisonFunctor f D).map g) = g := by
  apply comparisonFunctor_map_injective f D
  exact comparisonFunctor_map_assembleCommaHom f D ((comparisonFunctor f D).map g)

end SHIGURE.SemanticChanges.LiteralMixed
