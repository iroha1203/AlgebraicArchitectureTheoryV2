import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips

/-! # Independent endpoint identities and the assembled mixed identity -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Comparison API: the independent original endpoint identities supply their actual semantic square. -/
def independentIdentityPair (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C :=
  ⟨𝟙 (readSource f D C), 𝟙 (readTarget f D C), by
    change 𝟙 (readSource f D C) ≫ comparisonStateHom f D C =
      comparisonStateHom f D C ≫ (ClosedFixedTheory.pullback D f).map (𝟙 (readTarget f D C))
    simp only [Category.id_comp, Functor.map_id, Category.comp_id]⟩

/-- Theorem 7.6 API: assembling the independent endpoint identity pair yields the entire original mixed identity arrow. -/
theorem assemble_independentIdentityPair (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) : assembleCommaHom f D (independentIdentityPair f D C) = 𝟙 C := by
  apply comparisonFunctor_map_injective f D
  rw [comparisonFunctor_map_assembleCommaHom, Functor.map_id]
  rfl

/-- Identity-comparison API retains every original mixed carrier value, including all shared components. -/
theorem assemble_independentIdentityPair_apply (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) (s : SortName P Q) (x : C.model.obj.carrier s) :
    (assembleCommaHom f D (independentIdentityPair f D C)).modelHom.hom.onSort s x = x := by
  rw [assemble_independentIdentityPair]
  rfl

end SHIGURE.SemanticChanges.LiteralMixed
