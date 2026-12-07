import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictification

/-! # Whole original-record recovery from displayed diagram completions

The hatted general-diagram presentation reads the original record with
its composite fixed identification. Its inverse displays that very record
diagram. The natural unit uses the original θ in reverse on the displayed
completion, so the original record, witnesses, α and all comparisons remain.

Implementation notes: all categories are the actual two-fiber products from
the preceding leaf. The canonical θ is a natural isomorphism of their two
underlying-diagram projections. Its inverse naturality proves the comparison
part of the unit without unfolding a realization mode.
-/

universe j hj k hk a ha c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))

/-- Every original θ is the component of the canonical whole-diagram comparison between the two actual projections. -/
def expandedDiagramIdentification :
    CategoricalPullback.π₁ records (diagramCompletionUnderlying ι fixed) ⋙ records ≅
      CategoricalPullback.π₂ records (diagramCompletionUnderlying ι fixed) ⋙ diagramCompletionUnderlying ι fixed :=
  NatIso.ofComponents (fun x => x.iso) (fun f => f.w)

/-- Restore an original record and its specified α as the displayed actual completion, with identity θ. -/
def restoreOriginalDiagramRecords : OriginalDiagramRecordFiber ι fixed records ⥤ ExpandedDiagramRecords ι fixed records where
  obj x := ⟨x.fst, (⟨records.obj x.fst, x.snd, x.iso⟩ : DiagramCompletion ι fixed), Iso.refl _⟩
  map f := ⟨f.fst, ⟨records.map f.fst, f.snd, f.w⟩, by
    change records.map f.fst ≫ (𝟙 _) = (𝟙 _) ≫ records.map f.fst
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id x := by
    apply CategoricalPullback.hom_ext
    · rfl
    · apply CategoricalPullback.hom_ext
      · change records.map (𝟙 x.fst) = 𝟙 (records.obj x.fst)
        exact records.map_id x.fst
      · rfl
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · rfl
    · apply CategoricalPullback.hom_ext
      · change records.map (f.fst ≫ g.fst) = records.map f.fst ≫ records.map g.fst
        exact records.map_comp f.fst g.fst
      · rfl

/-- Restoration keeps the entire original record, including its original witnesses. -/
theorem restoreOriginalDiagramRecords_record (x : OriginalDiagramRecordFiber ι fixed records) :
    ((restoreOriginalDiagramRecords ι fixed records).obj x).fst = x.fst := rfl

/-- The displayed fixed identification is the originally supplied α, rather than a replacement choice. -/
theorem restoreOriginalDiagramRecords_identification (x : OriginalDiagramRecordFiber ι fixed records) :
    ((restoreOriginalDiagramRecords ι fixed records).obj x).snd.iso = x.iso := rfl

/-- The actual restored comparison contains the original whole record comparison. -/
theorem restoreOriginalDiagramRecords_map_record {x y : OriginalDiagramRecordFiber ι fixed records} (f : x ⟶ y) :
    ((restoreOriginalDiagramRecords ι fixed records).map f).fst = f.fst := rfl

/-- The unit returns the displayed diagram through the original θ inverse and leaves the original record untouched. -/
def expandedDiagramRecordUnitComponent (x : ExpandedDiagramRecords ι fixed records) :
    x ≅ (restoreOriginalDiagramRecords ι fixed records).obj ((collapseExpandedDiagramRecords ι fixed records).obj x) :=
  CategoricalPullback.mkIso (Iso.refl x.fst)
    (CategoricalPullback.mkIso x.iso.symm (Iso.refl x.snd.snd) (by
      change ((diagramRestriction ι).mapIso x.iso).inv ≫
        ((diagramRestriction ι).mapIso x.iso).hom ≫ x.snd.iso.hom = x.snd.iso.hom ≫ (𝟙 _)
      exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm)) (by
    change records.map (𝟙 x.fst) ≫ (𝟙 _) = x.iso.hom ≫ x.iso.inv
    exact ((Category.comp_id _).trans (records.map_id x.fst)).trans x.iso.hom_inv_id.symm)

/-- The counit restores the original record and original fixed identification after reading identity θ. -/
def expandedDiagramRecordCounitComponent (x : OriginalDiagramRecordFiber ι fixed records) :
    (collapseExpandedDiagramRecords ι fixed records).obj ((restoreOriginalDiagramRecords ι fixed records).obj x) ≅ x :=
  CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
    change (diagramRestriction ι).map (records.map (𝟙 x.fst)) ≫ x.iso.hom =
      ((diagramRestriction ι).map (𝟙 (records.obj x.fst)) ≫ x.iso.hom) ≫ (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])

/-- Whole natural recovery of every hatted object and every original record/displayed-completion comparison. -/
def expandedDiagramRecordUnit :
    𝟭 (ExpandedDiagramRecords ι fixed records) ≅
      collapseExpandedDiagramRecords ι fixed records ⋙ restoreOriginalDiagramRecords ι fixed records :=
  NatIso.ofComponents (expandedDiagramRecordUnitComponent ι fixed records) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · change f.fst ≫ (𝟙 _) = (𝟙 _) ≫ f.fst
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · apply CategoricalPullback.hom_ext
      · change f.snd.fst ≫ y.iso.inv = x.iso.inv ≫ records.map f.fst
        exact (expandedDiagramIdentification ι fixed records).inv.naturality f
      · exact Subsingleton.elim _ _)

/-- Whole natural recovery of every original record, α and comparison, with no essential-image choice. -/
def expandedDiagramRecordCounit :
    restoreOriginalDiagramRecords ι fixed records ⋙ collapseExpandedDiagramRecords ι fixed records ≅
      𝟭 (OriginalDiagramRecordFiber ι fixed records) :=
  NatIso.ofComponents (expandedDiagramRecordCounitComponent ι fixed records) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · change f.fst ≫ (𝟙 _) = (𝟙 _) ≫ f.fst
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact Subsingleton.elim _ _)

/-- The hatted general-diagram presentation and all independent original record solutions are explicitly equivalent. -/
def expandedDiagramRecordEquivalence : ExpandedDiagramRecords ι fixed records ≌ OriginalDiagramRecordFiber ι fixed records where
  functor := collapseExpandedDiagramRecords ι fixed records
  inverse := restoreOriginalDiagramRecords ι fixed records
  unitIso := expandedDiagramRecordUnit ι fixed records
  counitIso := expandedDiagramRecordCounit ι fixed records
  functor_unitIso_comp x := by
    apply CategoricalPullback.hom_ext
    · change (𝟙 x.fst) ≫ (𝟙 x.fst) = 𝟙 x.fst
      exact Category.id_comp _
    · exact Subsingleton.elim _ _

/-- Forward recovery retains the original record literally. -/
theorem expandedDiagramRecordEquivalence_record (x : ExpandedDiagramRecords ι fixed records) :
    ((expandedDiagramRecordEquivalence ι fixed records).functor.obj x).fst = x.fst := rfl

/-- The exact original identification is restriction of θ followed by the actual displayed α. -/
theorem expandedDiagramRecordEquivalence_identification (x : ExpandedDiagramRecords ι fixed records) :
    ((expandedDiagramRecordEquivalence ι fixed records).functor.obj x).iso =
      (diagramRestriction ι).mapIso x.iso ≪≫ x.snd.iso := rfl

/-- Every original record comparison remains the same whole record arrow after recovery. -/
theorem expandedDiagramRecordEquivalence_map_record {x y : ExpandedDiagramRecords ι fixed records} (f : x ⟶ y) :
    ((expandedDiagramRecordEquivalence ι fixed records).functor.map f).fst = f.fst := rfl

/-- All comparison Hom types are recovered, rather than just the existence of an isomorphism between objects. -/
def expandedDiagramRecordHomEquiv (x y : ExpandedDiagramRecords ι fixed records) :
    (x ⟶ y) ≃ ((collapseExpandedDiagramRecords ι fixed records).obj x ⟶
      (collapseExpandedDiagramRecords ι fixed records).obj y) :=
  (expandedDiagramRecordEquivalence ι fixed records).fullyFaithfulFunctor.homEquiv

/-- Both comparison constructions recover the entire original hatted comparison, including record witness loops. -/
theorem expandedDiagramRecordHomEquiv_left_inverse {x y : ExpandedDiagramRecords ι fixed records} (f : x ⟶ y) :
    (expandedDiagramRecordHomEquiv ι fixed records x y).symm
      (expandedDiagramRecordHomEquiv ι fixed records x y f) = f :=
  (expandedDiagramRecordHomEquiv ι fixed records x y).symm_apply_apply f

/-- Every independent original record/α comparison occurs and is restored as the entire same Hom. -/
theorem expandedDiagramRecordHomEquiv_right_inverse {x y : ExpandedDiagramRecords ι fixed records}
    (f : (collapseExpandedDiagramRecords ι fixed records).obj x ⟶
      (collapseExpandedDiagramRecords ι fixed records).obj y) :
    expandedDiagramRecordHomEquiv ι fixed records x y ((expandedDiagramRecordHomEquiv ι fixed records x y).symm f) = f :=
  (expandedDiagramRecordHomEquiv ι fixed records x y).apply_symm_apply f

end SHIGURE.ConstrainedChanges
