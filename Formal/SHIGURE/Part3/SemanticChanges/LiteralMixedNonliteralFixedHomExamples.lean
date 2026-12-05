import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNonliteralReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber

/-! # Actual Hom recovery for the nonliteral strict-let interpretation

Theorem 7.6 retains the independent changed source and original target for
the strict-let interpretation of fixed zero. Their actual quotient-target
arrow is constructed from the generated Laws, with no representative stored
in the arrow. Restoring the original source refutes existence of any actual
FixedHom, using preservation extracted from the arbitrary input arrow.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedNonliteralFixedHomExamples

open CategoryTheory LiteralMixed LiteralMixedNonliteralLawExamples

/-- The existing closed fixed theory of the strict-let example. -/
private abbrev P := ClosedFixedTheoryBasicExamples.fixedTheory
/-- The independent endpoints share the original prescribed fixed structure. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independently changed source has both original constants false. -/
private abbrev A := ClosedFixedTheoryBasicExamples.changedModel
/-- The independently supplied target retains its original one=true. -/
private abbrev B := ClosedFixedTheoryBasicExamples.originalModel

/-- The original raw family satisfies preservation through the actual nonliteral generated Laws. -/
def lawfulMaps : LawfulVariableMaps arrow D A B :=
  ⟨rawH A, LiteralMixedNonliteralReadbackExamples.canonical_preserves⟩

/-- The actual quotient-target FixedHom associated to the nonliteral example. -/
def actualHom : FixedModel.Hom A ((ClosedFixedTheory.pullback D arrow).obj B) :=
  fixedHomEquiv arrow D A B lawfulMaps

/-- The actual arrow retains each original fixed Bool value after reading the quotient target carrier. -/
theorem actualHom_readout (x : Bool) :
    cast (ClosedFixedTheory.pullbackObj_carrier D arrow B ())
      (actualHom.modelHom.hom.onSort () x) = x := by
  rw [show actualHom = fixedHomEquiv arrow D A B lawfulMaps from rfl, fixedHomEquiv_apply]
  simpa only [cast_eq] using completeMaps_fixed arrow D A B lawfulMaps.val () x

/-- The independent endpoint values differ as required by the nonliteral translation. -/
theorem original_endpoint_values :
    A.model.obj.total true Assignment.empty = false ∧
      B.model.obj.total true Assignment.empty = true :=
  ⟨ClosedFixedTheoryBasicExamples.changedModel_total true,
    ClosedFixedTheoryBasicExamples.originalModel_one⟩

/-- The original canonical comparison model belongs to the strict independent endpoint fiber. -/
def actualFiber : StrictEndpointFiber arrow D A B :=
  ⟨LiteralMixedNonliteralReadbackExamples.fixedModel,
    LiteralMixedNonliteralReadbackExamples.read_source,
    LiteralMixedNonliteralReadbackExamples.read_target⟩

/-- Reading this complete original mixed model gives the actual nonliteral FixedHom. -/
theorem actualFiber_hom : strictEndpointHomEquiv arrow D A B actualFiber = actualHom :=
  strictEndpointHomEquiv_assemble arrow D A B lawfulMaps

/-- Reconstructing the nonliteral actual Hom recovers the entire original strict-fiber model. -/
theorem actualHom_fiber : (strictEndpointHomEquiv arrow D A B).symm actualHom = actualFiber := by
  rw [← actualFiber_hom]
  exact strictEndpointHomEquiv_left_inverse arrow D A B actualFiber

/-- The all-Hom equivalence recovers every arbitrary original arrow at these endpoints whole. -/
theorem arbitrary_hom_roundtrip (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D arrow).obj B)) :
    fixedHomEquiv arrow D A B ((fixedHomEquiv arrow D A B).symm g) = g :=
  (fixedHomEquiv arrow D A B).apply_symm_apply g

/-- Strict-fiber reconstruction and readback also recover every arbitrary original arrow whole. -/
theorem arbitrary_strict_hom_roundtrip (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D arrow).obj B)) :
    strictEndpointHomEquiv arrow D A B ((strictEndpointHomEquiv arrow D A B).symm g) = g :=
  strictEndpointHomEquiv_right_inverse arrow D A B g

/-- The negative source substitution excludes every actual FixedHom, not only arrows built from the displayed family. -/
theorem original_source_no_hom :
    ¬ Nonempty (FixedModel.Hom B ((ClosedFixedTheory.pullback D arrow).obj B)) := by
  rintro ⟨g⟩
  have preserves := fromFixedHom_preserves arrow D B B g
  have raw_eq : fromFixedHomMaps arrow D B B g = rawH B := by
    funext s
    exact False.elim (s.property ⟨s.val, rfl⟩)
  rw [raw_eq] at preserves
  exact LiteralMixedNonliteralReadbackExamples.original_source_not_canonical
    ((comparisonTheory_holds_iff_primitivePreserves arrow D B B (rawH B)).mpr preserves)

end SHIGURE.SemanticChanges.LiteralMixedNonliteralFixedHomExamples
