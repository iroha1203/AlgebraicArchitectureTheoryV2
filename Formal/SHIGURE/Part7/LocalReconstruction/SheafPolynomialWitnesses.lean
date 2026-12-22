import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBounds
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples

/-! # Tests of polynomial graphs on module sheaves

## Implementation notes

The tests for Theorem 22.2a(3) use the original structure line on the integral spectrum or
the actual models of Part 3. We vary the proposed action on a point, a
section, or a primitive and test the corresponding condition directly.
The rank-one to rank-two comparison has valid module maps but fails the
quantity equation.
-/

namespace SHIGURE.Reconstruction.SheafPolynomial.Witnesses

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PolynomialRealizations
open ActualModelExamples SheafPolynomialQuadraticExamples SheafInterpretationExamples
open SheafPolynomialBasicExamples (unitPoint unitPoint_ne_zero)

noncomputable section

/-- The actual reduction of the integral spectrum used as a test morphism. -/
def reduction : Spec (.of (ZMod 2)) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (ZMod 2)))

/-- Fixing the unit at the original test forces its pullback to be fixed
on the closed fiber as well. -/
theorem naturality_test :
    let t := modulePointPullback (𝟙 base) reduction line unitPoint
    (∃ G : Graph line line, G.app base (𝟙 base) unitPoint = unitPoint ∧
      G.app _ (reduction ≫ 𝟙 base) t = t) ∧
    ¬ ∃ G : Graph line line, G.app base (𝟙 base) unitPoint = unitPoint ∧
      G.app _ (reduction ≫ 𝟙 base) t ≠ t := by
  intro t
  refine ⟨⟨Graph.read (SheafNaturalMap.identity line), ?_, ?_⟩, ?_⟩
  · exact Graph.app_read _ _ _ _
  · exact Graph.app_read _ _ _ _
  rintro ⟨G, h, he⟩
  have e := G.natural.naturality (𝟙 base) reduction unitPoint
  change modulePointPullback (𝟙 base) reduction line (G.app base (𝟙 base) unitPoint) =
    G.app _ (reduction ≫ 𝟙 base) t at e
  rw [h] at e
  exact he e.symm

/-- A section graph may send zero to zero. A proposal sending it to the
unit on the same open fails the scalar equation. -/
theorem section_test :
    (∃ G : SectionGraph line line, G.table.apply (op ⊤) 0 = 0) ∧
    ¬ ∃ G : SectionGraph line line, G.table.apply (op ⊤) 0 = (1 : Γ(base, ⊤)) := by
  refine ⟨⟨SectionGraph.read (𝟙 line), ?_⟩, ?_⟩
  · exact map_zero ((SectionGraph.read (𝟙 line)).assemble.val.app (op ⊤)).hom
  rintro ⟨G, h⟩
  letI : Nontrivial Γ(base, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  have e : G.table.apply (op ⊤) 0 = 0 := map_zero (G.assemble.val.app (op ⊤)).hom
  exact (one_ne_zero : (1 : Γ(base, ⊤)) ≠ 0) (h.symm.trans e)

/-- A zero section map acts by zero on the genuine unit point. Although
the identity is a valid point graph, combining its unit value with those
same section readings cannot form a comparison. -/
theorem comparison_test :
    (∃ C : Comparison line line, C.sections = SectionGraph.read 0 ∧
      C.points.app base (𝟙 base) unitPoint = 0) ∧
    ¬ ∃ C : Comparison line line, C.sections = SectionGraph.read 0 ∧
      C.points.app base (𝟙 base) unitPoint = unitPoint := by
  have zero_action (C : Comparison line line) (h : C.sections = SectionGraph.read 0) :
      C.points.app base (𝟙 base) unitPoint = 0 := by
    rw [C.action, h, SectionGraph.assemble_read, (Scheme.Modules.pullback (𝟙 base)).map_zero,
      comp_zero]
  refine ⟨⟨Comparison.read 0, rfl, zero_action _ rfl⟩, ?_⟩
  rintro ⟨C, hs, hp⟩
  exact unitPoint_ne_zero (hp.symm.trans (zero_action C hs))

/-- The generic fourth-power coefficient is seen by the graph on test schemes. -/
theorem graph_test :
    (Graph.read quartic).Bounded 4 ∧ ¬ (Graph.read quartic).Bounded 2 :=
  ⟨(Graph.bounded_read_iff _ _).mpr quartic_hasDegreeLE_four,
    fun h => quartic_not_hasDegreeLE_two ((Graph.bounded_read_iff _ _).mp h)⟩

/-- The same degree separation holds on the typed, interpreted primitive family. -/
theorem primitive_test :
    (Primitives.read unaryPulled.str).Bounded (unaryBounds 4) ∧
    ¬ (Primitives.read unaryPulled.str).Bounded (unaryBounds 2) :=
  ⟨(Primitives.bounded_read_iff _ _).mpr unaryPulled_hasDegreeFour,
    fun h => unaryPulled_not_hasDegreeTwo ((Primitives.bounded_read_iff _ _).mp h)⟩

/-- The local object test accepts degree four at the given ranks and
rejects degree two at those same ranks. -/
theorem table_test :
    ModelTable.tableCondition base _ unaryPulled.1 (unaryBounds 4) (ModelTable.read unaryPulled) ∧
    ¬ ModelTable.tableCondition base _ unaryPulled.1 (unaryBounds 2) (ModelTable.read unaryPulled) :=
  ⟨⟨rfl, primitive_test.1⟩, fun h => primitive_test.2 h.2⟩

/-- Replacing the written Law by the demand that the quantity fix every
state is detected on the same table, already on the identity test. -/
abbrev fixedQuantity : Theory := ⟨signature, Unit, fun _ => Law.equality quantityTerm (.var .here)⟩

/-- The actual zero structure succeeds for the written Law and fails
when required to fix the nonzero unit point. -/
theorem model_test :
    let p := Primitives.read (SheafPolynomialBasicExamples.zeroStructure base)
    (∃ A : ModelTable base theory, A.data = p) ∧
      ¬ ∃ A : ModelTable base fixedQuantity, A.data = p := by
  intro p
  refine ⟨⟨ModelTable.read (LocallyFreePolynomialModels.ofBounded
    (SheafPolynomialBasicExamples.zeroModel base)), rfl⟩, ?_⟩
  rintro ⟨A, h⟩
  have e := A.laws base (𝟙 base) ()
  rw [h, Primitives.evaluate_read] at e
  exact SheafPolynomialBasicExamples.falseLaw_not_holds e

/-- The noninvertible collapse has all comparison slots. The rectangular
inclusion has no such lift even though each sort carries an actual linear map. -/
theorem arrow_test :
    (∃ H : ModelTable.Hom (ModelTable.read quadratic) (ModelTable.read quadratic),
      H.assemble.onSort = collapse.onSort) ∧
    ¬ ∃ H : ModelTable.Hom (ModelTable.read quadratic) (ModelTable.read rectangular),
      H.assemble.onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := by
  refine ⟨⟨(ModelTable.reading base theory).map collapse,
    funext (ModelTable.reading_onSort collapse)⟩, ?_⟩
  rintro ⟨H, h⟩
  apply rectangularRawMaps_noHom
  refine ⟨eqToHom (ModelTable.assemble_read quadratic).symm ≫ H.assemble ≫
    eqToHom (ModelTable.assemble_read rectangular), ?_⟩
  funext s
  rw [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.comp_onSort,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.eqToHom_onSort]
  change 𝟙 _ ≫ H.assemble.onSort s ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  exact congrFun h s

end

end SHIGURE.Reconstruction.SheafPolynomial.Witnesses
