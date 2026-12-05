import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips

/-! # All actual mixed arrows and all original semantic squares

Theorem 7.6 gives a hom-set equivalence on every pair of actual mixed fixed
models. The inverse uses the independently supplied whole endpoint maps.
No condition on the comparison state arrow is imposed.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 hom equivalence: every original comma square has its unique actual mixed arrow. -/
def comparisonHomEquiv (f : P ⟶ Q) (D : Structure K) (C C' : ComparisonFixedModel f D) :
    FixedModel.Hom C C' ≃ ((comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C') where
  toFun := (comparisonFunctor f D).map
  invFun := assembleCommaHom f D
  left_inv := assembleCommaHom_comparisonFunctor_map f D
  right_inv := comparisonFunctor_map_assembleCommaHom f D

/-- Hom-equivalence API: its forward map is the original comparison functor's whole map. -/
theorem comparisonHomEquiv_apply (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : FixedModel.Hom C C') :
    comparisonHomEquiv f D C C' g = (comparisonFunctor f D).map g := rfl

/-- Hom-equivalence API: its inverse is assembly of the original whole endpoint maps. -/
theorem comparisonHomEquiv_symm_apply (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C') :
    (comparisonHomEquiv f D C C').symm m = assembleCommaHom f D m := rfl

/-- Theorem 7.6 fullness on all semantic squares, with assembly providing their actual preimages. -/
instance comparisonFunctorFull (f : P ⟶ Q) (D : Structure K) : (comparisonFunctor f D).Full where
  map_surjective m := ⟨assembleCommaHom f D m, comparisonFunctor_map_assembleCommaHom f D m⟩

/-- Assembly API: the original identity square assembles to the whole actual identity. -/
theorem assembleCommaHom_id (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    assembleCommaHom f D (𝟙 ((comparisonFunctor f D).obj C)) = 𝟙 C := by
  apply comparisonFunctor_map_injective f D
  rw [comparisonFunctor_map_assembleCommaHom, Functor.map_id]

/-- Assembly API: composition of any original squares assembles to composition of their whole mixed arrows. -/
theorem assembleCommaHom_comp (f : P ⟶ Q) (D : Structure K)
    {C C' C'' : ComparisonFixedModel f D}
    (m : (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C')
    (n : (comparisonFunctor f D).obj C' ⟶ (comparisonFunctor f D).obj C'') :
    assembleCommaHom f D (m ≫ n) = assembleCommaHom f D m ≫ assembleCommaHom f D n := by
  apply comparisonFunctor_map_injective f D
  rw [comparisonFunctor_map_assembleCommaHom, Functor.map_comp,
    comparisonFunctor_map_assembleCommaHom, comparisonFunctor_map_assembleCommaHom]

end SHIGURE.SemanticChanges.LiteralMixed
