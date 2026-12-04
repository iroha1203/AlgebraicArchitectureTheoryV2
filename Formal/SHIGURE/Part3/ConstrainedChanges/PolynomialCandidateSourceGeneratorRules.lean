import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSourceRules
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceGeneratorRows

/-! # Actual polynomial rules of the full original interpreted input -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.GeneratorTerms

open SHIGURE CategoryTheory PolynomialRules

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {S : NamedSource V k} (G : S.GeneratorTerms) (c : k →+* R)

/-- A comparison reflects the preservation square for each named native
component. The proof uses the actual named replacement and the original
tuple of transported arguments. -/
theorem nativeSquare_reflect {A B : SemanticData V.signature R} (m : SemanticComparison A B)
    (i : NativeIndex (S := S)) (h : G.NativeSquare i c B) : G.NativeSquare i c A := by
  intro T _ _ x
  let p := i.2.primitive
  let y (z : V.signature.InputCoordinate p.val) :=
    m.onCarrier (V.input p.val z.1) (fun j => x ⟨z.1,j⟩) z.2
  let term := G.native i.1 i.2
  let e := nativeStateInputs (S := S) i A x
  let F := namedComparisonMap (v := V.target i.1) (T := T) S.charts.declared S.geometry.native c m
  have sourceValues : m.onCarrier (S := T) (V.output p.val)
        (fun j => (A.primitive p.val j).run x) =
      fun j => (B.primitive p.val j).run y :=
    m.primitive p.val x
  have fixed := partIComparison_fixedCarrier_apply (T := T) m (V.output p.val) i.2.fixed
    (fun j => (A.primitive p.val j).run x)
  have source : (A.primitive p.val i.2.index).run x = (B.primitive p.val i.2.index).run y :=
    congrFun (fixed.symm.trans sourceValues) i.2.index
  have inputs : e.map F.onSort = nativeStateInputs (S := S) i B y := by
    let Γ (a : Fin (V.arity p.val)) := partISortMap i.1 (V.partIPrimitiveInput (V.source i.1) p a)
    apply (finAssignmentEquiv Γ).symm.injective
    funext a
    let s : V.SortAt (V.source i.1) := ⟨V.input p.val a, V.inputAt _ _ p.property a⟩
    change m.onCarrier (V.onSort i.1 s).val (e (finVar Γ a)) =
      nativeStateInputs (S := S) i B y (finVar Γ a)
    unfold e nativeStateInputs
    rw [finAssignment_finVar, finAssignment_finVar]
    exact (V.component i.1 s).comm m _
  have target : term.totalValue (namedStructure S.charts.declared S.geometry.native c A) e =
      term.totalValue (namedStructure S.charts.declared S.geometry.native c B)
        (nativeStateInputs (S := S) i B y) := by
    have carried := F.evaluates_map term _ _
      (term.evaluates_totalValue (namedStructure S.charts.declared S.geometry.native c A) e)
    rw [inputs] at carried
    exact term.evaluates_unique (namedStructure S.charts.declared S.geometry.native c B) _
      carried (term.evaluates_totalValue _ _)
  exact source.trans ((h T y).trans target.symm)

/-- All independent structural conditions of the original interpreted
input, including the native scalar generator squares. -/
def StructureHolds (A : SemanticData V.signature R) : Prop :=
  S.SourceStructureHolds c A ∧ ∀ i, G.NativeSquare i c A

/-- The actual candidate domain retains all structural conditions and the
original separately specified additional tests. -/
theorem admissible_iff_structure (A : SemanticData V.signature R) :
    SemanticAdmissible G.presentation c A ↔
      G.StructureHolds c A ∧ S.coordinateDisplay.base.Additional c A := by
  rw [G.semantic_iff, S.admissible_iff_sourceStructure]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- The permitted ambient comparisons preserve the whole structural domain. -/
theorem structure_of_comparison {A B : SemanticObject G.presentation.comparisonAmbient c}
    (m : A ⟶ B) (h : G.StructureHolds c A.val) : G.StructureHolds c B.val := by
  let X : SemanticObject S.presentation.comparisonAmbient c :=
    ⟨A.val, (S.presentation.comparisonAmbient_append_iff G.nativeRow c A.val).mp A.property⟩
  let Y : SemanticObject S.presentation.comparisonAmbient c :=
    ⟨B.val, (S.presentation.comparisonAmbient_append_iff G.nativeRow c B.val).mp B.property⟩
  exact ⟨S.sourceStructure_of_comparison c (A := X) (B := Y) m h.1,
    fun i => G.nativeSquare_reflect c m.symm i (h.2 i)⟩

/-- The only separate comparison-invariance condition is on the original
additional polynomials and units, after the entire structural domain. -/
def AdditionalInvariant : Prop :=
  ∀ (A B : SemanticObject G.presentation.comparisonAmbient c),
    G.StructureHolds c A.val → G.StructureHolds c B.val → (A ⟶ B) →
      (S.coordinateDisplay.base.Additional c A.val ↔ S.coordinateDisplay.base.Additional c B.val)

/-- The actual rule evaluator for the original named interpreted input is
locally sound, comparison invariant and an equivalence. -/
theorem generated_evaluation (extra : G.AdditionalInvariant c) :
    LocallySound (data G.presentation c) (predicates G.presentation c) ∧
    ComparisonInvariant (data G.presentation c) (predicates G.presentation c) ∧
    (actualEvaluation G.presentation c).IsEquivalence := by
  refine ⟨locallySound G.presentation c, ?_, ?_⟩
  · have transport : ∀ {A B : SemanticObject G.presentation.comparisonAmbient c}, (A ⟶ B) →
        SemanticAdmissible G.presentation c A.val → SemanticAdmissible G.presentation c B.val := by
      intro A B m h
      obtain ⟨ha, hx⟩ := (G.admissible_iff_structure c A.val).mp h
      have hb := G.structure_of_comparison c m ha
      exact (G.admissible_iff_structure c B.val).mpr ⟨hb, (extra A B ha hb m).mp hx⟩
    intro A B m
    exact ⟨transport m, transport (Groupoid.inv m)⟩
  · change (actualEquivalence G.presentation c).functor.IsEquivalence
    infer_instance

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.GeneratorTerms
