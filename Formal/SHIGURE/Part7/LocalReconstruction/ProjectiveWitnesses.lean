import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelBounds
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModuleTables
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples

/-! # Actual nonlinear operations on the projective module tables

## Implementation notes

For Theorem 22.2a(3), take the projective module of the quadratic state
sheaf and transport the independently defined fourth power to it. The
two inverse linear transports prove that the generic degree survives
the presentation. The typed tests also inspect a Law, a rank label and
two independent families of comparison maps.
-/

namespace SHIGURE.Reconstruction.ProjectiveTests.Witnesses

open AlgebraicGeometry CategoryTheory PolynomialRealizations SchemeDescent
open ActualModelExamples SheafPolynomialQuadraticExamples SheafInterpretationExamples
open ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

/-- Express an operation on an isomorphic sheaf by changing both ends. -/
def conjugate {X : Scheme} {E F : X.Modules} (e : E ≅ F) (η : SheafNaturalMap E E) :
    SheafNaturalMap F F :=
  ((SheafNaturalMap.ofModuleHom e.inv).comp η).comp (SheafNaturalMap.ofModuleHom e.hom)

/-- Conjugating twice restores the pointwise operation at every scheme. -/
theorem conjugate_cancel {X : Scheme} {E F : X.Modules} (e : E ≅ F) (η : SheafNaturalMap E E) :
    conjugate e.symm (conjugate e η) = η := by
  apply SheafNaturalMap.ext
  intro T g x
  have cancel (z : ModulePoint E g) :
      (z ≫ (Scheme.Modules.pullback g).map e.hom) ≫ (Scheme.Modules.pullback g).map e.inv = z := by
    rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  exact (cancel (η.app T g _)).trans (congrArg (η.app T g) (cancel x))

/-- A different presentation of the state sheaf has exactly the same
degree test, in both directions. -/
theorem conjugate_degree {X : Scheme} {E F : X.Modules} (e : E ≅ F)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (η : SheafNaturalMap E E) (d : ℕ) :
    HasSheafDegreeLE F F d (conjugate e η) ↔ HasSheafDegreeLE E E d η := by
  constructor
  · intro h
    have k : HasSheafDegreeLE E E d (conjugate e.symm (conjugate e η)) :=
      h.linearTransport e.hom e.inv hF hE hF hE d
    rw [conjugate_cancel] at k
    exact k
  · intro h
    exact h.linearTransport e.inv e.hom hE hF hE hF d

/-- The actual module assembled from the state tables of the many-sort object. -/
abbrev stateModule : ModuleCat ℤ :=
  (ModelTable.Presentation.choose (R := ℤ) quadratic).data.carrier .state

/-- Its associated sheaf is the original structure line. -/
def stateIso : SheafPolynomialQuadraticExamples.line ≅ sheaf stateModule :=
  (ModelTable.Presentation.choose (R := ℤ) quadratic).iso .state

/-- Read the fourth-power operation on tensors at every integer algebra. -/
def quarticGraph : Graph stateModule stateModule :=
  toTensor (SheafPolynomial.Graph.read (conjugate stateIso quartic))

/-- The generic bound of the test graph is the intrinsic one on the original line. -/
theorem quartic_degree (d : ℕ) :
    quarticGraph.Bounded d ↔
      HasSheafDegreeLE SheafPolynomialQuadraticExamples.line
        SheafPolynomialQuadraticExamples.line d quartic := by
  change (toSheaf quarticGraph).Bounded d ↔ _
  rw [quarticGraph, toSheaf_toTensor, SheafPolynomial.Graph.bounded_read_iff]
  exact conjugate_degree stateIso line_finiteLocallyFree (sheaf_finite stateModule) quartic d

/-- Generic evaluation on the integral chart forces every admissible cap
to be at least four, even on the chosen projective presentation. -/
theorem exact_quartic_degree (d : ℕ) : quarticGraph.Bounded d ↔ 4 ≤ d := by
  rw [quartic_degree]
  constructor
  · intro h
    letI : Nontrivial Γ(base, ⊤) :=
      (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
    have e := h line_finiteLocallyFree.quasiCoherent line_finiteLocallyFree.quasiCoherent
      chart Unit Unit lineBasis lineBasis ()
    rw [quartic_generic, MvPolynomial.totalDegree_X_pow] at e
    exact e
  · intro h qcE qcF U ι κ _ _ bE bF j
    exact (quartic_hasDegreeLE_four qcE qcF U ι κ bE bF j).trans h

/-- Both degree outcomes are visible on the algebra-test graph itself. -/
theorem graph_test : quarticGraph.Bounded 4 ∧ ¬ quarticGraph.Bounded 2 :=
  ⟨(quartic_degree 4).mpr quartic_hasDegreeLE_four,
    fun h => quartic_not_hasDegreeLE_two ((quartic_degree 2).mp h)⟩

/-- The exact rank and degree tests on the entire interpreted table.
The unary inclusion reads back the quartic and projection recovers the
original typed operation, including its true coproduct of inputs. -/
theorem interpreted_bounds_iff (rank : ModelExamples.theory.signature.SortType → ℕ) (d : ℕ) :
    ModelTable.bounds ℤ ModelExamples.theory rank (unaryBounds d)
      ((ModelTable.reading ℤ ModelExamples.theory).obj unaryPulled) ↔
      rank () = 1 ∧ 4 ≤ d := by
  rw [ModelTable.bounds_read_iff]
  have degree := (quartic_degree d).symm.trans (exact_quartic_degree d)
  constructor
  · rintro ⟨hr, hd⟩
    have h := (hd.1 ()).precomp unarySection unaryInput_finiteLocallyFree
      line_finiteLocallyFree line_finiteLocallyFree d
    rw [unarySection_total_map, square_comp_square_eq_quartic] at h
    exact ⟨(congrFun hr ()).symm, degree.mp h⟩
  · rintro ⟨hr, hd⟩
    refine ⟨?_, ?_, fun q => isEmptyElim q⟩
    · funext s
      cases s
      exact hr.symm
    · intro f
      cases f
      rw [unaryPulled_total_map, square_comp_square_eq_quartic]
      exact (degree.mpr hd).precomp unaryProjection line_finiteLocallyFree
        unaryInput_finiteLocallyFree line_finiteLocallyFree d

/-- The independently interpreted typed model is admitted with degree four
and rejected at the same ranks with degree two. -/
theorem model_bounds_test :
    let G := (ModelTable.reading ℤ ModelExamples.theory).obj unaryPulled
    ModelTable.bounds ℤ ModelExamples.theory unaryPulled.1 (unaryBounds 4) G ∧
      ¬ ModelTable.bounds ℤ ModelExamples.theory unaryPulled.1 (unaryBounds 2) G := by
  intro G
  exact ⟨(ModelTable.bounds_read_iff ℤ _ _ _ unaryPulled).mpr ⟨rfl, unaryPulled_hasDegreeFour⟩,
    fun h => unaryPulled_not_hasDegreeTwo
      ((ModelTable.bounds_read_iff ℤ _ _ _ unaryPulled).mp h).2⟩

/-- A presentation of the actual two-dimensional state cannot pass off
the module table of the integer line as its state carrier. -/
theorem presentation_test :
    (∃ P : ModelTable.Presentation (R := ℤ) rectangular, (P.modules .state).HasRank 2) ∧
    ¬ ∃ P : ModelTable.Presentation (R := ℤ) rectangular,
      P.modules .state = ModuleGraphs.Local.read (ModuleCat.of ℤ ℤ) := by
  refine ⟨⟨ModelTable.Presentation.choose (R := ℤ) rectangular, ?_⟩, ?_⟩
  · exact (ModelTable.Presentation.choose (R := ℤ) rectangular).rank .state
  rintro ⟨P, hp⟩
  have h : (P.modules .state).HasRank 2 := P.rank .state
  rw [hp] at h
  exact ModuleGraphs.Local.integer_rank.2 h

/-- The modified theory asks that the quantity fix every state. -/
abbrev fixedQuantity : Theory := ⟨signature, Unit, fun _ => Law.equality quantityTerm (.var .here)⟩

/-- The same primitive tables cannot validate the extra quantity requirement.
The counterexample is the actual unit point of the original zero structure. -/
theorem law_test :
    let A := LocallyFreePolynomialModels.ofBounded (SheafPolynomialBasicExamples.zeroModel base)
    let P := ModelTable.Presentation.choose (R := ℤ) A
    (∃ G : ModelTable ℤ theory, G.data = P.data) ∧
      ¬ ∃ G : ModelTable ℤ fixedQuantity, G.data = P.data := by
  intro A P
  refine ⟨⟨P.read, rfl⟩, ?_⟩
  rintro ⟨G, h⟩
  have he := (G.data.laws_iff (T := fixedQuantity)).mp G.laws base (𝟙 base) ()
  rw [h, P.assemble_data] at he
  apply SheafPolynomialBasicExamples.falseLaw_not_holds
  exact Structure.law_holds_of_iso
    (A.str.transportTestStructureIso P.family P.iso base (𝟙 base)).symm he

/-- Evaluate a comparison on the original models using their actual
chosen carrier isomorphisms. -/
def recovered {A B : LocallyFreePolynomialModels base theory}
    (F : ModelTable.Hom ((ModelTable.reading ℤ theory).obj A)
      ((ModelTable.reading ℤ theory).obj B)) : A ⟶ B :=
  (ModelTable.Presentation.choose (R := ℤ) A).recover.inv ≫
    (ModelTable.assembly ℤ theory).map F ≫ (ModelTable.Presentation.choose (R := ℤ) B).recover.hom

/-- The collapse occurs in the projective tables. No local comparison
realizes the independently proposed rectangular family. -/
theorem arrow_test :
    let readTables := ModelTable.reading ℤ theory
    (∃ F : ModelTable.Hom (readTables.obj quadratic) (readTables.obj quadratic),
      recovered (A := quadratic) (B := quadratic) F = collapse) ∧
    ¬ ∃ F : ModelTable.Hom (readTables.obj quadratic) (readTables.obj rectangular),
      (recovered (A := quadratic) (B := rectangular) F).onSort = SheafPolynomialPreservationExamples.rectangularRawMaps := by
  intro readTables
  refine ⟨⟨readTables.map collapse, ?_⟩, ?_⟩
  · simp only [recovered, readTables, ModelTable.reading_map, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨F, h⟩
    exact rectangularRawMaps_noHom ⟨recovered F, h⟩

end

end SHIGURE.Reconstruction.ProjectiveTests.Witnesses
