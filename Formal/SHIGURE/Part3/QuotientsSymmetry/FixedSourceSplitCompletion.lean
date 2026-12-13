import Formal.SHIGURE.Part3.QuotientsSymmetry.WalkingSplitDiagramApi
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedSourceSplittings
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase

/-! # All fixed-source completions of the split diagram

Chapter 9.3, final split-diagram paragraph: the two-fiber completion with only
the original-state vertex fixed is equivalent to the strict fixed-source
splitting groupoid. In the unary-system meaning category, it is consequently
equivalent to the discrete groupoid of preserving idempotents.

## Implementation notes

The original `DiagramCompletion` retains its entire natural identification.
Strictification transports both split arrows using its component, and the
comparison inverse reconstructs the original-state component from the two
identifications. Thus no completion data or comparisons are discarded before
the equivalence is proved. The one-vertex fixed diagram has no nonidentity
edges, so its entire natural identification is determined by that component.
-/

universe u v

noncomputable section

namespace SHIGURE.QuotientsSymmetry.WalkingSplit

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C]

/-- Chapter 9.3 fixed subdiagram: only the original-state object is specified. -/
def fixedSourceDiagram (S : C) : Discrete PUnit ⥤ C :=
  Discrete.functor (fun _ => S)

/-- The actual Definition 8.11 completion, with its full fixed natural isomorphism. -/
abbrev SourceSplitCompletion (S : C) :=
  DiagramCompletion sourceInclusion (fixedSourceDiagram S)

/-- Read the component of the specified fixed-diagram identification. -/
def sourceIdentification {S : C} (D : SourceSplitCompletion S) :
    D.fst.of.obj source ≅ S :=
  (fixedIdentification sourceInclusion (fixedSourceDiagram S) D).app ⟨PUnit.unit⟩

/-- Equation (8.2) API: the original-state comparison preserves the chosen identification. -/
theorem sourceIdentification_comp {S : C} {D D' : SourceSplitCompletion S}
    (β : D ⟶ D') :
    β.fst.iso.hom.app source ≫ (sourceIdentification D').hom =
      (sourceIdentification D).hom := by
  have h := diagramCompletion_comparison sourceInclusion (fixedSourceDiagram S) β
  exact congrArg (fun e => e.hom.app ⟨PUnit.unit⟩) h

/-- Equation (8.2) determines the original-state comparison from the fixed identifications. -/
theorem sourceComparison_eq {S : C} {D D' : SourceSplitCompletion S} (β : D ⟶ D') :
    β.fst.iso.hom.app source =
      (sourceIdentification D).hom ≫ (sourceIdentification D').inv := by
  calc
    β.fst.iso.hom.app source =
        (β.fst.iso.hom.app source ≫ (sourceIdentification D').hom) ≫
          (sourceIdentification D').inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [sourceIdentification_comp β]

/-- Transport API: the inverse original-state identifications satisfy the comparison square. -/
theorem sourceIdentification_inv_comp {S : C} {D D' : SourceSplitCompletion S}
    (β : D ⟶ D') :
    (sourceIdentification D).inv ≫ β.fst.iso.hom.app source =
      (sourceIdentification D').inv := by
  rw [sourceComparison_eq β, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Chapter 9.3 strictification: transport both arrows along the actual fixed identification. -/
@[simps]
def strictSourceSplitting {S : C} (D : SourceSplitCompletion S) : FixedSourceSplitting S where
  target := D.fst.of.obj target
  q := (sourceIdentification D).inv ≫ D.fst.of.map q
  s := D.fst.of.map s ≫ (sourceIdentification D).hom
  section_q := by
    rw [Category.assoc, ← Category.assoc (sourceIdentification D).hom,
      Iso.hom_inv_id, Category.id_comp, ← D.fst.of.map_comp, section_q,
      D.fst.of.map_id]

/-- Chapter 9.3: transport every comparison, keeping its quotient-state component. -/
@[simps]
def strictSourceComparisons (S : C) : SourceSplitCompletion S ⥤ FixedSourceSplitting S where
  obj := strictSourceSplitting
  map {D D'} β :=
    { map := β.fst.iso.hom.app target
      quotient_comm := by
        change ((sourceIdentification D).inv ≫ D.fst.of.map q) ≫
          β.fst.iso.hom.app target = (sourceIdentification D').inv ≫ D'.fst.of.map q
        rw [Category.assoc, β.fst.iso.hom.naturality q, ← Category.assoc,
          sourceIdentification_inv_comp β]
      section_comm := by
        change D.fst.of.map s ≫ (sourceIdentification D).hom =
          β.fst.iso.hom.app target ≫ (D'.fst.of.map s ≫ (sourceIdentification D').hom)
        rw [← sourceIdentification_comp β, ← Category.assoc,
          β.fst.iso.hom.naturality s, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Comparison API: the complete completion comparison is determined by its quotient component. -/
theorem sourceCompletion_hom_ext {S : C} {D D' : SourceSplitCompletion S}
    {β γ : D ⟶ D'}
    (h : β.fst.iso.hom.app target = γ.fst.iso.hom.app target) : β = γ := by
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply diagramNatTrans_ext
    · exact (sourceComparison_eq β).trans (sourceComparison_eq γ).symm
    · exact h
  · exact Subsingleton.elim _ _

/-- With the source fixed in §9.3, evaluation recovers the quotient component needed to reconstruct
a diagram isomorphism. -/
@[simps]
def fixedSourceTarget (S : C) : FixedSourceSplitting S ⥤ C where
  obj Z := Z.target
  map f := f.map

/-- Reconstruct the full natural isomorphism from a strictly fixed comparison.
The original-state component is recovered from both specified identifications. -/
def sourceComparisonIso {S : C} {D D' : SourceSplitCompletion S}
    (f : strictSourceSplitting D ⟶ strictSourceSplitting D') : D.fst.of ≅ D'.fst.of :=
  diagramNatIso D.fst.of D'.fst.of
    (sourceIdentification D ≪≫ (sourceIdentification D').symm)
    ((fixedSourceTarget S).mapIso (asIso f))
    (by
      have h := congrArg (fun k => (sourceIdentification D).hom ≫ k) f.quotient_comm
      simpa only [strictSourceSplitting_q, Category.assoc, Iso.hom_inv_id_assoc,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
        fixedSourceTarget_map] using h)
    (by
      have h := congrArg (fun k => k ≫ (sourceIdentification D').inv) f.section_comm
      simpa only [strictSourceSplitting_s, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        asIso_hom, fixedSourceTarget_map] using h)

/-- Reconstruct the actual Definition 8.11 comparison, including Equation (8.2). -/
def sourceCompletionComparison {S : C} {D D' : SourceSplitCompletion S}
    (f : strictSourceSplitting D ⟶ strictSourceSplitting D') : D ⟶ D' :=
  endpointFiberHom _ _ ⟨sourceComparisonIso f⟩ (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext ⟨x⟩
    cases x
    change (sourceComparisonIso f).hom.app source ≫ (sourceIdentification D').hom =
      (sourceIdentification D).hom
    simp only [sourceComparisonIso, diagramNatIso_hom_app_source, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Comparison normal form: strictification recovers exactly the supplied quotient comparison. -/
@[simp] theorem sourceCompletionComparison_target {S : C} {D D' : SourceSplitCompletion S}
    (f : strictSourceSplitting D ⟶ strictSourceSplitting D') :
    (sourceCompletionComparison f).fst.iso.hom.app target = f.map := by
  simp only [sourceCompletionComparison, endpointFiberHom_fst, sourceComparisonIso,
    diagramNatIso_hom_app_target, Functor.mapIso_hom, asIso_hom, fixedSourceTarget_map]

/-- Chapter 9.3 comparison classification: all comparisons are recovered bijectively. -/
def strictSourceComparisonsFullyFaithful (S : C) :
    (strictSourceComparisons S).FullyFaithful where
  preimage := sourceCompletionComparison
  map_preimage f := by
    apply FixedSourceSplitting.Hom.ext
    exact sourceCompletionComparison_target f
  preimage_map f := by
    apply sourceCompletion_hom_ext
    exact sourceCompletionComparison_target ((strictSourceComparisons S).map f)

/-- Interpret a strict splitting as an actual completion with identity fixed identification. -/
def sourceCompletionOfSplitting {S : C} (Z : FixedSourceSplitting S) : SourceSplitCompletion S :=
  diagramCompletionObj sourceInclusion (fixedSourceDiagram S) (diagram Z.toSplitting)
    (Discrete.natIso (fun _ => Iso.refl S))

/-- Strictification of the canonical completion recovers the given split arrows up to
an actual comparison whose quotient component is the identity. -/
def sourceCompletionOfSplittingComparison {S : C} (Z : FixedSourceSplitting S) :
    strictSourceSplitting (sourceCompletionOfSplitting Z) ⟶ Z where
  map := 𝟙 Z.target
  quotient_comm := by
    change (𝟙 S ≫ (diagram Z.toSplitting).map q) ≫ 𝟙 Z.target = Z.q
    rw [diagram_map_q]
    change (𝟙 S ≫ Z.q) ≫ 𝟙 Z.target = Z.q
    rw [Category.id_comp, Category.comp_id]
  section_comm := by
    change (diagram Z.toSplitting).map s ≫ 𝟙 S = 𝟙 Z.target ≫ Z.s
    rw [diagram_map_s]
    change Z.s ≫ 𝟙 S = 𝟙 Z.target ≫ Z.s
    rw [Category.comp_id, Category.id_comp]

/-- Chapter 9.3: source-only DiagramCompletion and strict fixed-source splittings
have the same objects up to comparison and bijectively the same comparisons. -/
theorem strictSourceComparisons_isEquivalence (S : C) :
    (strictSourceComparisons S).IsEquivalence := by
  let ff := strictSourceComparisonsFullyFaithful S
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := ⟨fun Z => ⟨sourceCompletionOfSplitting Z,
        ⟨asIso (sourceCompletionOfSplittingComparison Z)⟩⟩⟩ }

/-- Chapter 9.3 source-only strictification equivalence for an arbitrary meaning category. -/
def sourceSplittingsEquivalence (S : C) :
    SourceSplitCompletion S ≌ FixedSourceSplitting S := by
  letI := strictSourceComparisons_isEquivalence S
  exact (strictSourceComparisons S).asEquivalence

variable {E O : Type u}

/-- Chapter 9.3: read the transported split composite from an actual source-only completion. -/
def sourceCompletionIdempotents (A : UnarySystem E O) :
    SourceSplitCompletion A ⥤ Discrete (FixedSourceIdempotent A) :=
  strictSourceComparisons A ⋙ FixedSourceSplitting.toIdempotents A

/-- Equation (9.6) readout: the classified endomorphism is the original composite
transported along the specified identification, in categorical composition order. -/
theorem sourceCompletionIdempotents_map (A : UnarySystem E O) (D : SourceSplitCompletion A) :
    ((sourceCompletionIdempotents A).obj D).as.val =
      (sourceIdentification D).inv ≫ D.fst.of.map q ≫
        D.fst.of.map s ≫ (sourceIdentification D).hom := by
  change ((sourceIdentification D).inv ≫ D.fst.of.map q) ≫
      (D.fst.of.map s ≫ (sourceIdentification D).hom) = _
  exact Category.assoc _ _ _

/-- Chapter 9.3: all source-only completions are classified by the discrete groupoid of
preserving idempotents, using actual images for the inverse construction. -/
def sourceCompletionIdempotentsEquivalence (A : UnarySystem E O) :
    SourceSplitCompletion A ≌ Discrete (FixedSourceIdempotent A) :=
  (sourceSplittingsEquivalence A).trans (FixedSourceSplitting.idempotentsEquivalence A)

/-- Image inverse API: a preserving idempotent yields an actual split-diagram completion
by the image projection and inclusion already constructed in Theorem 9.8. -/
def sourceCompletionOfIdempotent {A : UnarySystem E O} (N : FixedSourceIdempotent A) :
    SourceSplitCompletion A :=
  sourceCompletionOfSplitting (FixedSourceSplitting.ofIdempotent N)

/-- Image inverse readout: constructing the image completion recovers the supplied
preserving idempotent exactly. -/
theorem sourceCompletionOfIdempotent_readout {A : UnarySystem E O}
    (N : FixedSourceIdempotent A) :
    ((sourceCompletionIdempotents A).obj (sourceCompletionOfIdempotent N)).as = N := by
  apply Subtype.ext
  change (𝟙 A ≫ (diagram (FixedSourceSplitting.ofIdempotent N).toSplitting).map q) ≫
      ((diagram (FixedSourceSplitting.ofIdempotent N).toSplitting).map s ≫ 𝟙 A) = N.val
  rw [diagram_map_q, diagram_map_s]
  change (𝟙 A ≫ (FixedSourceSplitting.ofIdempotent N).q) ≫
      ((FixedSourceSplitting.ofIdempotent N).s ≫ 𝟙 A) = N.val
  rw [Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.QuotientsSymmetry.WalkingSplit
