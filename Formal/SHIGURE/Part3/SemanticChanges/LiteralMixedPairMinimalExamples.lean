import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedBoolComparisonReadout

/-! # Independently supplied endpoint pairs assemble actual nontrivial comparisons

Theorem 7.6 is tested with original endpoint identity and Bool negation,
constructed without an input mixed arrow. Their semantic square follows
from the actual constant H values. The wrong target identity cannot lift.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixedPairMinimalExamples
open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedBoolComparisonMaps

/-- The original empty fixed structure in the independent Bool endpoint pair. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- An independently constructed actual source identity arrow between the original source reducts. -/
def sourceIdentity (c : Bool) : FixedModel.Hom
    (readSource oneSortArrow D (model c)) (readSource oneSortArrow D (model (!c))) :=
  FixedModel.Hom.mk (ObjectProperty.homMk {
    onSort := fun _ x => x
    total_comm := fun n => PEmpty.elim n
    relation_mem := fun n => PEmpty.elim n
    partial_mem := fun n => PEmpty.elim n
    partial_comm := fun n => PEmpty.elim n
    quantity_comm := fun n => PEmpty.elim n }) (by intro k; exact PEmpty.elim k)

/-- An independently constructed actual target-negation arrow; no mixed comparison is supplied. -/
def targetNegation (c : Bool) : FixedModel.Hom
    (readTarget oneSortArrow D (model c)) (readTarget oneSortArrow D (model (!c))) :=
  FixedModel.Hom.mk (ObjectProperty.homMk {
    onSort := fun s x => cast (right_carrier D boolEndpoint boolEndpoint s).symm
      (!(cast (right_carrier D boolEndpoint boolEndpoint s) x))
    total_comm := fun n => PEmpty.elim n
    relation_mem := fun n => PEmpty.elim n
    partial_mem := fun n => PEmpty.elim n
    partial_comm := fun n => PEmpty.elim n
    quantity_comm := fun n => PEmpty.elim n }) (by intro k; exact PEmpty.elim k)

/-- Original source API: the independently supplied source map is identity at every original input. -/
theorem sourceIdentity_apply (c : Bool) (s : Unit)
    (x : (readSource oneSortArrow D (model c)).model.obj.carrier s) :
    (sourceIdentity c).modelHom.hom.onSort s x = x := rfl

/-- Original target API: all native Bool values are negated by the independently supplied target map. -/
theorem targetNegation_apply (c : Bool) (s : Unit)
    (x : (readTarget oneSortArrow D (model c)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s) ((targetNegation c).modelHom.hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) := by
  change cast (right_carrier D boolEndpoint boolEndpoint s)
    (cast (right_carrier D boolEndpoint boolEndpoint s).symm
      (!(cast (right_carrier D boolEndpoint boolEndpoint s) x))) = _
  simp only [cast_cast, cast_eq]

/-- The independent endpoint pair satisfies the actual quotient-pullback square, derived from the original constant H values. -/
theorem pair_square (c : Bool) :
    sourceIdentity c ≫ comparisonStateHom oneSortArrow D (model (!c)) =
      comparisonStateHom oneSortArrow D (model c) ≫
        (ClosedFixedTheory.pullback D oneSortArrow).map (targetNegation c) := by
  apply FixedModel.Hom.ext_variable
  intro s nonfixed x
  apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D oneSortArrow
    (readTarget oneSortArrow D (model (!c))) s)).injective
  simp only [Equiv.cast_apply, FixedModel.Hom.modelHom_comp, Model.comp_apply]
  rw [comparisonStateHom_apply, ClosedFixedTheory.pullback_map_apply, comparisonStateHom_apply]
  rw [completeMaps_variable oneSortArrow D (readSource oneSortArrow D (model (!c)))
      (readTarget oneSortArrow D (model (!c))) (readVariableMaps oneSortArrow D (model (!c))) ⟨s, nonfixed⟩,
    completeMaps_variable oneSortArrow D (readSource oneSortArrow D (model c))
      (readTarget oneSortArrow D (model c)) (readVariableMaps oneSortArrow D (model c)) ⟨s, nonfixed⟩]
  apply (Equiv.cast (right_carrier D boolEndpoint boolEndpoint
    (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s))).injective
  simp only [Equiv.cast_apply]
  rw [read_map_constant, targetNegation_apply, read_map_constant]

/-- The independent endpoint pair defines an actual comma morphism, before any mixed arrow is constructed. -/
def independentPair (c : Bool) :
    (comparisonFunctor oneSortArrow D).obj (model c) ⟶
      (comparisonFunctor oneSortArrow D).obj (model (!c)) :=
  ⟨sourceIdentity c, targetNegation c, pair_square c⟩

/-- Theorem 7.6 builds an actual mixed arrow from the independently supplied source identity and target negation. -/
def assembledComparison (c : Bool) : FixedModel.Hom (model c) (model (!c)) :=
  assembleCommaHom oneSortArrow D (independentPair c)

/-- Whole comparison API: assembly reads back the entire independently supplied pair, rather than just its projections. -/
theorem assembledComparison_readback (c : Bool) :
    (comparisonFunctor oneSortArrow D).map (assembledComparison c) = independentPair c :=
  comparisonFunctor_map_assembleCommaHom oneSortArrow D (independentPair c)

/-- The inconsistent target-identity candidate cannot lift even though the compatible negation pair does. -/
theorem wrong_target_identity_rejected :
    ¬ ∃ g : FixedModel.Hom (model false) (model true),
      ∀ (s : Unit) (x : (readTarget oneSortArrow D (model false)).model.obj.carrier s),
        cast (right_carrier D boolEndpoint boolEndpoint s)
            ((readTargetMap oneSortArrow D g).modelHom.hom.onSort s x) =
          cast (right_carrier D boolEndpoint boolEndpoint s) x :=
  LiteralMixedBoolComparisonReadout.no_identity_target

end SHIGURE.SemanticChanges.LiteralMixedPairMinimalExamples
